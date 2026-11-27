import Mathlib

/-!
# Exact-answer specification for the Shannon capacity of odd cycles

At each positive block length use the independence number of the strong power
of the cycle. An answer is a proposed function of the cycle size. Its value
must dominate every finite-block rate, and every strictly smaller real must be
exceeded by some finite-block rate. These two conditions determine the supremum
without choosing an unproved numerical formula.

Source: https://github.com/gokhanmergen/information-theory-problems/blob/main/problems/shannon-capacity-c7.md
-/

namespace SevenCycle

/-- Two distinct words can be confused exactly when each coordinate is equal or adjacent. -/
def wordGraph (m length : ℕ) : SimpleGraph (Fin length → Fin m) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ (SimpleGraph.cycleGraph m).Adj (x i) (y i)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, fun i => (h.2 i).imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The offset selects precisely the positive block lengths. -/
noncomputable def blockRate (m k : ℕ) : ℝ :=
  ((wordGraph m (k + 1)).indepNum : ℝ) ^ (1 / ((k : ℝ) + 1))

def IsExactValue (m : ℕ) (c : ℝ) : Prop :=
  (∀ k, blockRate m k ≤ c) ∧ ∀ b < c, ∃ k, b < blockRate m k

/-- Answer interface for the catalog entry. Index zero includes the seven-cycle. -/
def AnswersOddCycles (candidate : ℕ → ℝ) : Prop :=
  ∀ j, IsExactValue (2 * j + 7) (candidate (2 * j + 7))

theorem exactValue_iff_isLUB (m : ℕ) (c : ℝ) :
    IsExactValue m c ↔ IsLUB (Set.range (blockRate m)) c := by
  constructor
  · rintro ⟨upper, approach⟩
    constructor
    · rintro _ ⟨k, rfl⟩
      exact upper k
    · intro b hb
      by_contra! h
      obtain ⟨k, hk⟩ := approach b h
      exact (not_lt_of_ge (hb (Set.mem_range_self k))) hk
  · rintro ⟨upper, least⟩
    constructor
    · exact fun k => upper (Set.mem_range_self k)
    · intro b h
      by_contra! all_le
      have hcb : c ≤ b := least (by rintro _ ⟨k, rfl⟩; exact all_le k)
      exact (not_lt_of_ge hcb) h

theorem exactValue_unique {m : ℕ} {c d : ℝ}
    (hc : IsExactValue m c) (hd : IsExactValue m d) : c = d :=
  ((exactValue_iff_isLUB m c).mp hc).unique ((exactValue_iff_isLUB m d).mp hd)

/-- At block length k+1 there are only m^(k+1) possible words. -/
theorem blockRate_le_alphabet (m k : ℕ) : blockRate m k ≤ m := by
  obtain ⟨s, hs⟩ := (wordGraph m (k + 1)).exists_isNIndepSet_indepNum
  have hn : (wordGraph m (k + 1)).indepNum ≤ m ^ (k + 1) := by
    rw [← hs.card_eq]
    simpa using s.card_le_univ
  have hr : ((wordGraph m (k + 1)).indepNum : ℝ) ≤ (m : ℝ) ^ (k + 1) := by
    exact_mod_cast hn
  unfold blockRate
  calc
    _ ≤ ((m : ℝ) ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) :=
      Real.rpow_le_rpow (by positivity) hr (by positivity)
    _ = _ := by simpa [one_div] using
        (Real.pow_rpow_inv_natCast (x := (m : ℝ)) (n := k + 1) (by positivity) (by omega))

noncomputable def capacity (m : ℕ) : ℝ := sSup (Set.range (blockRate m))

theorem exactValue_iff_eq_capacity (m : ℕ) (c : ℝ) :
    IsExactValue m c ↔ c = capacity m := by
  have hb : BddAbove (Set.range (blockRate m)) := by
    refine ⟨(m : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    exact blockRate_le_alphabet m k
  have hc : IsLUB (Set.range (blockRate m)) (capacity m) :=
    isLUB_csSup (Set.range_nonempty _) hb
  rw [exactValue_iff_isLUB]
  exact ⟨fun h => h.unique hc, fun h => h.symm ▸ hc⟩

end SevenCycle
