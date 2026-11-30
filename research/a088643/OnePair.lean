import PairRepair

namespace RocheRestart.OnePair
open RocheRestart.PairRepair (Absorbs countParity extend_absorber)
open RocheRestart.StablePairs (Paired interval_paired)

/-- The integer form of Nagura's 1952 prime-interval estimate. -/
def Nagura := ∀ m : ℕ, 26 ≤ m → ∃ p, p.Prime ∧ m<p ∧ 5*p ≤ 6*m

private lemma enough_partners (estimate : Nagura) (n : ℕ) (lo : 4≤n) (even : n%2=0) :
    ∀ x ∈ Finset.Icc (topPrime n-n) n,
      1 ≤ ((Finset.Icc 1 (topPrime n-n-1)).filter fun y => 0<y ∧ (x+y).Prime).card := by
  by_cases large : 26≤n
  · obtain ⟨p,pr,above,bound⟩ := estimate (5*n/3) (by omega)
    obtain ⟨q,qr,qn,qsmall⟩ := estimate n large
    obtain ⟨np,hi,top,cap⟩ := topPrime_spec n (by omega)
    have odd := pr.eq_two_or_odd
    have pcap := cap p pr (by omega)
    intro x xm
    obtain ⟨xl,xn⟩ := Finset.mem_Icc.mp xm
    apply Finset.card_pos.mpr
    refine ⟨q-x,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega,?_⟩⟩
    rwa [show x+(q-x)=q by omega]
  · interval_cases n <;> first | omega | decide +kernel

private lemma tiny (n : ℕ) (even : n%2=0) (small : n<4) : Absorbs (Finset.Icc 1 n) 1 := by
  have e : n=0 ∨ n=2 := by omega
  rcases e with rfl|rfl
  · intro M _ _ _ _
    simpa using Paired.empty
  · intro M sub _ eq _
    have base : Finset.Icc 1 2=({1,2}:Finset ℕ) := by decide
    rw [base] at sub ⊢
    have cover (z) (zm : z∈M) : z=1 ∨ z=2 := by simpa using sub zm
    by_cases one : 1∈M <;> by_cases two : 2∈M
    · have full : M={1,2} := by ext z;simp;grind
      simp [full,Paired.empty]
    · have lone : M={1} := by ext z;simp;grind
      rw [lone] at eq
      exact (by decide : countParity {1} 0 ≠ countParity {1} 1) eq |>.elim
    · have lone : M={2} := by ext z;simp;grind
      rw [lone] at eq
      exact (by decide : countParity {2} 0 ≠ countParity {2} 1) eq |>.elim
    · have empty : M=∅ := by ext z;simp;grind
      simpa [empty,base] using interval_paired 1 (Or.inl rfl) 2 (by decide)

/-- Every canonical prime pairing of [1,n], n even, withstands the removal
of any one odd and any one even vertex. The only imported mathematical input
in this implication is the explicitly stated prime-interval estimate. -/
theorem interval_absorbs_one (estimate : Nagura) (n : ℕ) (even : n%2=0) :
    Absorbs (Finset.Icc 1 n) 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<4
    · exact tiny n even small
    have lower := topPrime_spec n (by omega)
    have odd := lower.2.2.1.eq_two_or_odd
    apply extend_absorber (a:=1) (n:=n) (d:=1) (Or.inl rfl) (by omega) (by omega)
    · exact ih _ (by omega) (by omega)
    · exact enough_partners estimate n (by omega) even

theorem delete_one_pair (estimate : Nagura) {n x y : ℕ} (even : n%2=0)
    (xm : x∈Finset.Icc 1 n) (ym : y∈Finset.Icc 1 n) (opposite : x%2≠y%2) :
    Paired (Finset.Icc 1 n \ {x,y}) := by
  apply interval_absorbs_one estimate n even {x,y} (Finset.insert_subset xm (Finset.singleton_subset_iff.mpr ym))
  · intro z zm
    rcases Finset.mem_insert.mp zm with rfl|m
    · exact (Finset.mem_Icc.mp xm).1
    · rw [Finset.mem_singleton.mp m];exact (Finset.mem_Icc.mp ym).1
  all_goals
    have ne : x≠y := by omega
    by_cases x0 : x%2=0
    · have y1 : y%2=1 := by omega
      simp [countParity,Finset.filter_insert,Finset.filter_singleton,x0,y1]
    · have x1 : x%2=1 := by omega
      have y0 : y%2=0 := by omega
      simp [countParity,Finset.filter_insert,Finset.filter_singleton,x1,y0]

#print axioms delete_one_pair
end RocheRestart.OnePair
