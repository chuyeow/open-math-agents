import WindowSplice

namespace RocheRestart.FiniteRows
open OMA.S_oeis_a088643 (next build row)

/-- A bit at position v means that v remains unused. -/
def Represents (n : ℕ) (r : List ℕ) (bits : ℕ) : Prop :=
  ∀ v, bits.testBit v = true ↔ v ∈ left n r

def initial (n : ℕ) := (2^(n-1)-1) <<< 1

lemma initial_ok (n : ℕ) : Represents n [n] (initial n) := by
  intro v
  simp only [initial,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
    decide_eq_true_eq,mem_left,List.mem_singleton]
  omega

lemma erase_ok {n bits z : ℕ} {r : List ℕ} (rep : Represents n r bits)
    (old : bits.testBit z=true) : Represents n (r++[z]) (bits ^^^ 2^z) := by
  intro v
  rw [Nat.testBit_xor,Nat.testBit_two_pow,left_step,Finset.mem_erase]
  by_cases eq : z=v
  · subst v; simp [old]
  · simp [eq,Ne.symm eq,rep v]

def choices (P bits x : ℕ) := bits &&& (P >>> x)

lemma largest {n P bits : ℕ} {r : List ℕ} (nr : n ∈ r) (rep : Represents n r bits)
    (bound : r.getLast! ≤ n) (primes : ∀ s<2*n, P.testBit s = true ↔ s.Prime)
    (nonzero : choices P bits r.getLast! ≠ 0) :
    next n r = some (choices P bits r.getLast!).log2 := by
  let options := choices P bits r.getLast!
  have member (v : ℕ) : options.testBit v = true ↔ v ∈ left n r ∧ (v+r.getLast!).Prime := by
    simp only [options,choices,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true,rep v]
    constructor
    · rintro ⟨m,prime⟩
      obtain ⟨vp,vn,free⟩ := mem_left.mp m
      have ne : v ≠ n := fun e => free (e ▸ nr)
      exact ⟨m,(Nat.add_comm _ _ ▸ (primes _ (by omega)).mp prime)⟩
    · rintro ⟨m,prime⟩
      obtain ⟨vp,vn,free⟩ := mem_left.mp m
      have ne : v ≠ n := fun e => free (e ▸ nr)
      exact ⟨m,(primes _ (by omega)).mpr (by rwa [Nat.add_comm])⟩
  obtain ⟨m,prime⟩ := (member options.log2).mp (Nat.testBit_log2 nonzero)
  obtain ⟨zp,zn,free⟩ := mem_left.mp m
  have ne : options.log2 ≠ n := fun e => free (e ▸ nr)
  apply next_of_largest zp (by omega) free prime
  intro v bigger vn edge
  by_contra available
  have bit := (member v).mpr ⟨mem_left.mpr ⟨by omega,vn.le,available⟩,edge⟩
  have le := Nat.ge_two_pow_of_testBit bit
  have hi := (Nat.log2_eq_iff (n:=options) (k:=options.log2) nonzero).mp rfl
  have cmp := Nat.pow_le_pow_of_le (a:=2) (by decide) (show options.log2+1≤v by omega)
  omega

def run (P n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, bits => bits == 0
  | fuel+1, x, bits =>
      if bits = 0 then true
      else if x < n ∧ bits = initial x then true
      else
        let opts := choices P bits x
        if opts = 0 then false
        else let z := opts.log2
             run P n fuel z (bits ^^^ (2^z))

lemma empty_of_zero {n bits : ℕ} {r : List ℕ} (rep : Represents n r bits)
    (zero : bits=0) : left n (build n n r) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨vp,vn,free⟩ := mem_left.mp hv
  have old : v ∉ r := fun m => free (mem_build m)
  have b := (rep v).mpr (mem_left.mpr ⟨vp,vn,old⟩)
  simp [zero] at b

lemma run_sound (P n : ℕ) (primes : ∀ s<2*n, P.testBit s = true ↔ s.Prime)
    (smaller : ∀ x<n, 1 ≤ x → (row x).toFinset=Finset.Icc 1 x)
    (fuel : ℕ) (r : List ℕ) (bits : ℕ) (nr : n∈r) (rep : Represents n r bits)
    (xp : 1 ≤ r.getLast!) (xn : r.getLast! ≤ n)
    (yes : run P n fuel r.getLast! bits = true) :
    left n (build n n r) = ∅ := by
  induction fuel generalizing r bits with
  | zero => exact empty_of_zero rep (by simpa [run] using yes)
  | succ f ih =>
    by_cases zero : bits=0
    · exact empty_of_zero rep zero
    by_cases reuse : r.getLast! < n ∧ bits=initial r.getLast!
    · let x := r.getLast!
      have sets : left n r = left x [x] := by
        ext v
        exact (rep v).symm.trans (reuse.2.symm ▸ initial_ok x v)
      have eql := build_same_left n nr (show x∈[x] by simp) sets (by simp [x])
      have b := build_of_stuck (row_stopped x) (n-x)
      change build x (n-x) (build x x [x])=row x at b
      rw [←build_add,show x+(n-x)=n by dsimp [x];omega] at b
      rw [eql,b,left,smaller x reuse.1 xp,Finset.sdiff_self]
    · let opts := choices P bits r.getLast!
      by_cases dead : opts=0
      · have bad : choices P bits r.getLast! = 0 := dead
        simp only [run,if_neg zero,if_neg reuse,if_pos bad,Bool.false_eq_true] at yes
      have mv := largest nr rep xn primes dead
      let z := opts.log2
      change next n r=some z at mv
      obtain ⟨zn,zp,free,edge⟩ := legal_next mv
      have live := (rep z).mpr (mem_left.mpr ⟨zp,zn.le,free⟩)
      have rest : run P n f z (bits ^^^ 2^z) = true := by
        have liveOpts : choices P bits r.getLast! ≠ 0 := dead
        simpa only [run,if_neg zero,if_neg reuse,if_neg liveOpts] using yes
      have finished := ih (r++[z]) _ (List.mem_append_left _ nr) (erase_ok rep live)
        (by simpa using zp) (by simpa using zn.le) (by simpa using rest)
      have one : build n 1 r = r++[z] := by simp [build,mv]
      have stop : next n (build n n r) = none := stopped_of_remaining_le _ _ _
        ((Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range n))
      rw [←one,←build_add,Nat.add_comm 1 n,build_add,build_of_stuck stop] at finished
      exact finished

end RocheRestart.FiniteRows

namespace RocheRestart.FiniteRows
open OMA.S_oeis_a088643 (row)

/-- A balanced conjunction over an interval of length 2^d. Kernel reduction
therefore needs only logarithmic nesting for the conjunction itself. -/
def allBlock (ok : ℕ → Bool) (off : ℕ) : ℕ → Bool
  | 0 => ok off
  | d+1 => allBlock ok off d && allBlock ok (off+2^d) d

lemma allBlock_sound {ok : ℕ → Bool} (d off : ℕ) (h : allBlock ok off d = true)
    (i : ℕ) (lo : off ≤ i) (hi : i < off+2^d) : ok i = true := by
  induction d generalizing off with
  | zero => have eq : off=i := by simp at hi; omega
            simpa [allBlock,eq] using h
  | succ d ih =>
    simp only [allBlock,Bool.and_eq_true] at h
    by_cases cut : i < off+2^d
    · exact ih off h.1 lo cut
    · apply ih (off+2^d) h.2 (by omega)
      rw [pow_succ] at hi;omega

def primeTest (P s : ℕ) := P.testBit s == decide s.Prime
def rowTest (P n : ℕ) := run P n n n (initial n)

theorem through_block (P d : ℕ)
    (primes : allBlock (primeTest P) 0 (d+1)=true)
    (rows : allBlock (rowTest P) 0 d=true) :
    ∀ n < 2^d, 1 ≤ n → (row n).toFinset = Finset.Icc 1 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro lim pos
    have matchPrimes (s : ℕ) (bound : s < 2*n) : P.testBit s = true ↔ s.Prime := by
      have b := allBlock_sound _ _ primes s (by omega) (by rw [pow_succ];omega)
      simp only [primeTest,beq_iff_eq] at b
      simp [b]
    have checked := allBlock_sound _ _ rows n (by omega) (by simpa using lim)
    have noneLeft := run_sound P n matchPrimes (fun x hx => ih x hx (by omega))
      n [n] _ (by simp) (initial_ok n) (by simpa using pos) (by simp) (by simpa [rowTest] using checked)
    change left n (row n) = ∅ at noneLeft
    ext z
    simp only [List.mem_toFinset,Finset.mem_Icc]
    constructor
    · exact build_bounds (n:=n) (f:=n) (r:=[n]) (by simp [pos]) z
    · intro range; by_contra missing
      have bad := (mem_left (r:=row n)).mpr ⟨range.1,range.2,missing⟩
      simp [noneLeft] at bad

#print axioms through_block
end RocheRestart.FiniteRows
