import CertifiedRows

namespace RocheRestart.CrossingGate
open OMA.S_oeis_a088643 (row build next)
open FiniteRows (run initial)

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
open Finset

-- Bits of primes below 88. The following finite proof checks every bit.
def table : ℕ := 0x8828828208a20a08a28ac

private theorem table_ok (s : ℕ) (hs : s < 88) : table.testBit s = true ↔ s.Prime := by
  have cert : ∀ i : Fin 88, table.testBit i.val = true ↔ i.val.Prime := by decide +kernel
  exact cert ⟨s,hs⟩

def optional (c : ℕ) : List ℕ :=
  ((List.range 18).map (·+26)).filter (fun u => decide (u≠c ∧ ¬(u+c).Prime))

def badBits : ℕ := 0xb0c17fffffe

def verdict (c bits : ℕ) := run table 44 44 c bits || (c == 29 && bits == badBits)

def casesOK (c : ℕ) : List ℕ → ℕ → ℤ → Bool
  | [], bits, bal => if bal = 1-((c%2:ℕ):ℤ) then verdict c bits else true
  | u::us, bits, bal => casesOK c us bits bal &&
      casesOK c us (bits ||| 2^u) (bal+weight u)

private theorem initial_cases (c : ℕ) (lo : 26≤c) (hi : c≤43) :
    casesOK c (optional c) (initial 26) 1 = true := by
  interval_cases c <;> decide +kernel

private lemma optional_spec {u c : ℕ} :
    u∈optional c ↔ 26≤u ∧ u≤43 ∧ u≠c ∧ ¬(u+c).Prime := by
  simp only [optional,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j,jh,rfl⟩,ne,pr⟩
    exact ⟨by omega,by omega,ne,pr⟩
  · rintro ⟨lo,hi,ne,pr⟩
    exact ⟨⟨u-26,by omega,by omega⟩,ne,pr⟩

private lemma optional_nd (c : ℕ) : (optional c).Nodup := by
  apply List.Nodup.filter
  exact List.Nodup.map (by intro a b eq; dsimp at eq; omega) List.nodup_range

private theorem select_case (c : ℕ) (target : Finset ℕ)
    (balance : ∑ u∈target, weight u = 1-((c%2:ℕ):ℤ)) (us : List ℕ)
    (built : Finset ℕ) (bits : ℕ)
    (rep : ∀ u, bits.testBit u = true ↔ u∈built)
    (sub : built⊆target) (covers : target⊆built∪us.toFinset)
    (fresh : ∀ u∈us, u∉built) (nd : us.Nodup)
    (yes : casesOK c us bits (∑ u∈built,weight u) = true) :
    ∃ m, (∀ u, m.testBit u=true ↔ u∈target) ∧ verdict c m = true := by
  induction us generalizing built bits with
  | nil =>
    have eq : target=built := Subset.antisymm (by simpa using covers) sub
    subst built
    exact ⟨bits,rep,by simpa [casesOK,balance] using yes⟩
  | cons a us ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp yes
    have absent := fresh a (by simp)
    have nd' := List.nodup_cons.mp nd
    by_cases take : a∈target
    · apply ih (insert a built) (bits ||| 2^a)
      · intro u
        simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,rep,mem_insert]
        tauto
      · exact insert_subset take sub
      · intro u um
        rcases mem_union.mp (covers um) with b|l
        · exact mem_union_left _ (mem_insert_of_mem b)
        · rcases List.mem_cons.mp (List.mem_toFinset.mp l) with rfl|old
          · exact mem_union_left _ (mem_insert_self ..)
          · exact mem_union_right _ (List.mem_toFinset.mpr old)
      · intro u um
        simp only [mem_insert,not_or]
        exact ⟨fun eq => nd'.1 (eq ▸ um),fresh u (by simp [um])⟩
      · exact nd'.2
      · simpa [sum_insert absent,add_comm] using right
    · apply ih built bits rep sub
      · intro u um
        rcases mem_union.mp (covers um) with b|l
        · exact mem_union_left _ b
        · rcases List.mem_cons.mp (List.mem_toFinset.mp l) with rfl|old
          · contradiction
          · exact mem_union_right _ (List.mem_toFinset.mpr old)
      · exact fun u um => fresh u (by simp [um])
      · exact nd'.2
      · exact left

/-- A finite classification of all parity-compatible unused sets at the last
departure above 25, when all active values are at most 43. -/
theorem mask_classification {c : ℕ} (S : Finset ℕ) (lo : 26≤c) (hi : c≤43)
    (low : Icc 1 25 ⊆ S) (cap : ∀ u∈S, u≤43)
    (pos : ∀ u∈S, 1≤u) (fresh : c∉S)
    (skip : ∀ u∈S, 25<u → ¬(u+c).Prime)
    (bal : ∑ u∈S, weight u = 1-((c%2:ℕ):ℤ)) :
    ∃ m, (∀ u, m.testBit u=true ↔ u∈S) ∧ verdict c m=true := by
  have bits (u : ℕ) : (initial 26).testBit u=true ↔ u∈Icc 1 25 := by
    rw [FiniteRows.initial_ok,mem_left]
    simp only [List.mem_singleton,mem_Icc]
    omega
  have one : ∑ u∈Icc 1 25,weight u = 1 := by decide +kernel
  apply select_case c S bal (optional c) (Icc 1 25) (initial 26) bits low
  · intro u um
    by_cases small : u≤25
    · exact mem_union_left _ (mem_Icc.mpr ⟨pos u um,small⟩)
    · exact mem_union_right _ (List.mem_toFinset.mpr (optional_spec.mpr
        ⟨by omega,cap u um,fun eq => fresh (eq ▸ um),skip u um (by omega)⟩))
  · intro u um incl
    have sz := (optional_spec.mp um).1
    have upper := (mem_Icc.mp incl).2
    omega
  · exact optional_nd _
  · rw [one]
    exact initial_cases c lo hi

#print axioms mask_classification
end RocheRestart.CrossingGate

namespace RocheRestart.CrossingGate
open OMA.S_oeis_a088643 (row build next)
open Finset

/-- This test concerns the actual prefix immediately before the first move
to [1,25]. Its original start may be arbitrarily large. -/
theorem finish_except (n j z : ℕ) (hn : 25≤n)
    (r : List ℕ) (history : r=build n j [n])
    (low : ∀ u∈Icc 1 25, u∉r) (cLo : 26≤r.getLast!) (cHi : r.getLast!≤43)
    (cap : ∀ u∈left n r, u≤43) (move : next n r=some z) (cross : z≤25)
    (good : ¬(r.getLast!=29 ∧ ∀ v, badBits.testBit v=true ↔ v∈left n r)) :
    (row n).toFinset=Icc 1 n := by
  let c := r.getLast!
  let S := left n r
  have nr : n∈r := history ▸ mem_build (r:=[n]) (by simp)
  have cm : c∈r := mem_last_of_ne_nil (List.ne_nil_of_mem nr)
  have nf : c∉S := fun w => (mem_left.mp w).2.2 cm
  have lower : Icc 1 25 ⊆ S := by
    intro u um
    obtain ⟨lp,hp⟩ := mem_Icc.mp um
    exact mem_left.mpr ⟨lp,by omega,low u um⟩
  have skip (u) (um : u∈S) (hi : 25<u) (pr : (u+c).Prime) : False := by
    obtain ⟨w,hw,le⟩ := choose_left nr um pr
    have eq := Option.some.inj (hw.symm.trans move)
    omega
  have balance : ∑ u∈S,weight u = 1-((c%2:ℕ):ℤ) := by
    simpa only [S,c,history] using balanced_prefix n j (by omega)
  obtain ⟨bits,rep,result⟩ := mask_classification S cLo cHi lower cap
    (fun u um => (mem_left.mp um).1) nf skip balance
  have pass : FiniteRows.run table 44 44 c bits=true := by
    simp only [verdict,Bool.or_eq_true] at result
    rcases result with ok|exception
    · exact ok
    · obtain ⟨cc,bb⟩ := Bool.and_eq_true_iff.mp exception
      have rb : bits=badBits := beq_iff_eq.mp bb
      exact (good ⟨beq_iff_eq.mp cc,rb ▸ rep⟩).elim
  let past := 44::((Icc 1 43 \ S).toList ++ [c])
  have root : 44∈past := by simp [past]
  have last_append (q : List ℕ) (y : ℕ) : (q++[y]).getLast! = y := by simp
  have last : past.getLast! = c := last_append (44::(Icc 1 43 \ S).toList) c
  have same : left 44 past=S := by
    ext u
    rw [mem_left]
    simp only [past,List.mem_cons,List.mem_append,Finset.mem_toList,mem_sdiff,mem_Icc,
      List.not_mem_nil,or_false]
    constructor
    · rintro ⟨hu,hu',out⟩
      by_contra away
      have ne : u≠44 := fun eq => out (Or.inl eq)
      exact out (Or.inr (Or.inl ⟨⟨hu,by omega⟩,away⟩))
    · intro um
      have h := cap u um
      have pos := (mem_left.mp um).1
      exact ⟨pos,by omega,by
        rintro (eq|⟨_,absent⟩|eq)
        · omega
        · exact absent um
        · exact nf (eq ▸ um)⟩
  have represented : FiniteRows.Represents 44 past bits := fun u => by rw [same]; exact rep u
  have finished := FiniteRows.run_sound table 44 table_ok
    (fun x xh xp => CertifiedRows.through_1023 x xp (by omega)) 44 past bits root represented
    (by rw [last]; dsimp [c]; omega) (by rw [last]; dsimp [c]; omega) (by rwa [last])
  have transfer := build_same_left 44 nr root same.symm last.symm
  have endState : left n (build n 44 r)=∅ := transfer.trans finished
  ext u
  simp only [List.mem_toFinset,mem_Icc]
  constructor
  · exact build_bounds (n:=n) (r:=[n]) (f:=n) (by simp;omega) u
  · intro h
    have seen : u∈build n 44 r := by
      by_contra old
      have bad := (mem_left (r:=build n 44 r)).mpr ⟨h.1,h.2,old⟩
      simp [endState] at bad
    exact prefix_contained n (j+44) u (by simpa only [build_add,←history] using seen)

#print axioms finish_except
end RocheRestart.CrossingGate

namespace RocheRestart.CrossingGate
open OMA.S_oeis_a088643 (row build next)
open Finset

theorem finish_at_crossing (n j z : ℕ) (hn : 25≤n) (r : List ℕ)
    (hist : r=build n j [n]) (low : ∀ u∈Icc 1 25, u∉r)
    (cl : 26≤r.getLast!) (ch : r.getLast!≤42) (cap : ∀ u∈left n r, u≤42)
    (move : next n r=some z) (cross : z≤25) : (row n).toFinset=Icc 1 n := by
  apply finish_except n j z hn r hist low cl (by omega) (fun u um => (cap u um).trans (by decide)) move cross
  rintro ⟨_,bits⟩
  have le := cap 43 ((bits 43).mp (by decide +kernel))
  omega

private theorem predecessor_check (d : Fin 50) : 26≤d.val → (29+d.val).Prime →
    ∃ u : Fin 44, badBits.testBit u.val=true ∧
      (u.val=d.val ∨ 29<u.val ∧ (u.val+d.val).Prime) := by
  have all : ∀ a : Fin 50, 26≤a.val → (29+a.val).Prime →
      ∃ u : Fin 44, badBits.testBit u.val=true ∧
        (u.val=a.val ∨ 29<u.val ∧ (u.val+a.val).Prime) := by decide +kernel
  exact all d

/-- At cap 43 the only additional obstruction cannot have a previous
upper source at most 49. -/
theorem finish_with_previous (n j c z : ℕ) (hn : 25≤n) (pre : List ℕ)
    (hist : pre++[c]=build n j [n]) (root : n∈pre)
    (low : ∀ u∈Icc 1 25, u∉pre++[c]) (cl : 26≤c) (ch : c≤43)
    (cap : ∀ u∈left n (pre++[c]), u≤43) (arrive : next n pre=some c)
    (dl : 26≤pre.getLast!) (dh : pre.getLast!≤49)
    (move : next n (pre++[c])=some z) (cross : z≤25) :
    (row n).toFinset=Icc 1 n := by
  apply finish_except n j z hn (pre++[c]) hist low (by simpa using cl) (by simpa using ch) cap move cross
  rintro ⟨bad,bits⟩
  have eq : c=29 := by simpa using bad
  have ⟨_,_,_,prime⟩ := legal_next arrive
  obtain ⟨u,mask,act⟩ := predecessor_check ⟨pre.getLast!,by omega⟩ dl (eq ▸ prime)
  obtain ⟨pos,hi,free⟩ := mem_left.mp ((bits u.val).mp mask)
  have old : u.val∉pre := fun m => free (List.mem_append_left _ m)
  rcases act with hit|⟨gt,pr⟩
  · exact old (hit ▸ mem_last_of_ne_nil (List.ne_nil_of_mem root))
  · obtain ⟨v,decision,ge⟩ := choose_left root (mem_left.mpr ⟨pos,hi,old⟩) pr
    have same := Option.some.inj (decision.symm.trans arrive)
    omega

/-- The relaxed configuration's exact remaining set after its greedy run. -/
theorem exceptional_omissions :
    let r := [44,27,30,31,32,33,36,37,38,39,42,29]
    left 44 (build 44 44 r) = {1,4} := by decide +kernel

#print axioms finish_at_crossing
#print axioms finish_with_previous
#print axioms exceptional_omissions
end RocheRestart.CrossingGate
