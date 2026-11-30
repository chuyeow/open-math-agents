import FastRows
import Lean.Elab.Command

namespace RocheRestart.Certified4095
open FiniteRows FastRows
open OMA.S_oeis_a088643 (row)

-- Bit i is set for a prime i below 8192. The certificate checks every bit.
private def table : ℕ := 0x800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

def trial (s : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => trial s d && decide (d+1 < 2 ∨ d+1 = s ∨ s%(d+1)≠0)

lemma trial_iff (s d : ℕ) : trial s d = true ↔
    ∀ k, 2 ≤ k → k ≤ d → k ∣ s → k=s := by
  induction d with
  | zero => simp [trial]; omega
  | succ d ih =>
    rw [trial,Bool.and_eq_true,ih,decide_eq_true_eq]
    constructor
    · rintro ⟨h,extra⟩ k lo hi dvd
      by_cases lt : k ≤ d
      · exact h k lo lt dvd
      · have eq : k=d+1 := by omega
        subst k
        rcases extra with small|same|no
        · omega
        · exact same
        · exact (no (Nat.mod_eq_zero_of_dvd dvd)).elim
    · intro h
      refine ⟨fun k lo hi dv => h k lo (by omega) dv, ?_⟩
      by_cases lo : 2 ≤ d+1
      · by_cases dv : d+1 ∣ s
        · exact Or.inr (Or.inl (h _ lo (by omega) dv))
        · exact Or.inr (Or.inr (fun eq => dv (Nat.dvd_of_mod_eq_zero eq)))
      · exact Or.inl (by omega)

def primeSmall (s : ℕ) := decide (2 ≤ s) && trial s 90

lemma primeSmall_iff {s : ℕ} (hi : s < 8192) : primeSmall s=true ↔ s.Prime := by
  rw [primeSmall,Bool.and_eq_true,decide_eq_true_eq,trial_iff]
  constructor
  · intro ⟨lo,h⟩
    by_contra composite
    have small := Nat.minFac_sq_le_self (n:=s) (by omega) composite
    have fac : (Nat.minFac s).Prime := Nat.minFac_prime (by omega)
    have bound : Nat.minFac s ≤ 90 := by
      by_contra! bad
      have le := Nat.pow_le_pow_left (show 91 ≤ Nat.minFac s by omega) 2
      omega
    exact composite ((h _ fac.two_le bound (Nat.minFac_dvd s)) ▸ fac)
  · intro p
    refine ⟨p.two_le,?_⟩
    intro k hk _ dvd
    rcases (Nat.dvd_prime p).mp dvd with eq|eq
    · omega
    · exact eq

private def checkPrime (s : ℕ) := bitAt table s == primeSmall s

private lemma joinBlocks {ok : ℕ → Bool} {a d : ℕ} (l : allBlock ok a d=true)
    (r : allBlock ok (a+2^d) d=true) : allBlock ok a (d+1)=true :=
  Bool.and_eq_true_iff.mpr ⟨l,r⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
/-- Emit small, opaque proofs with explicit offsets so the kernel can release
each calculation before checking the next one. Each leaf uses kernel reduction. -/
elab "certifyBlocks " name:ident " using " pred:term " depths " depth:num group:num leaf:num : command => do
  let d := depth.getNat
  let g := group.getNat
  let l := leaf.getNat
  unless l ≤ g && g ≤ d do throwError "expected leaf ≤ group ≤ depth"
  let splits := Syntax.mkNumLit (toString (g-l))
  let mut terms : Array (TSyntax `term) := #[]
  for i in [0:2^(d-g)] do
    let n := mkIdent (name.getId.appendAfter s!"_part{i}")
    let offset := Syntax.mkNumLit (toString (i*2^g))
    elabCommand (← `(private theorem $n : allBlock $pred $offset $group = true := by
      iterate $splits:num all_goals apply joinBlocks
      all_goals as_aux_lemma => decide +kernel))
    terms := terms.push (← `($n))
  for j in [g:d] do
    let mut nextLevel : Array (TSyntax `term) := #[]
    for i in [0:terms.size/2] do
      let offset := Syntax.mkNumLit (toString (2*i*2^j))
      let level := Syntax.mkNumLit (toString j)
      let left := terms[2*i]!
      let right := terms[2*i+1]!
      nextLevel := nextLevel.push (← `(@joinBlocks $pred $offset $level $left $right))
    terms := nextLevel
  let tree := terms[0]!
  elabCommand (← `(private theorem $name : allBlock $pred 0 $depth = true := $tree))

certifyBlocks primeChecks using checkPrime depths 13 10 4
certifyBlocks rowChecks using (rowFast table) depths 12 4 0

private theorem primes : allBlock (primeTest table) 0 13=true := by
  apply allBlock_of_all
  intro i lo hi
  have h := allBlock_sound _ _ primeChecks i lo hi
  simp only [checkPrime,bitAt_eq,beq_iff_eq] at h
  have eq := primeSmall_iff (s:=i) (by norm_num at hi; omega)
  unfold primeTest
  rw [h]
  cases he : primeSmall i <;> simp_all

private theorem rows : allBlock (rowTest table) 0 12=true := by
  apply allBlock_of_all
  intro i lo hi
  exact row_fast_sound _ _ (allBlock_sound _ _ rowChecks i lo hi)

theorem through_4095 (n : ℕ) (pos : 1 ≤ n) (bound : n ≤ 4095) :
    (row n).toFinset=Finset.Icc 1 n :=
  through_block table 12 primes rows n (by norm_num; omega) pos

#print axioms through_4095
end RocheRestart.Certified4095
