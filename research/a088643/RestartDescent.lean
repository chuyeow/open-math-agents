import EndpointMatching

namespace RocheRestart.RestartDescent
open OMA.S_oeis_a088643 (row)
open Finset

/-- The state at the very first entry at most H. The budget controls the
number of remaining high values, while 2H bounds each of them. -/
def AtHeight (n H budget : ℕ) : Prop :=
  ∃ (pre : List ℕ) (x : ℕ) (tail : List ℕ), row n=pre++x::tail ∧
    (∀ y∈pre, H<y) ∧ 9*H≤10*x ∧ x≤H ∧
    ((Ioc H n) \ pre.toFinset).card ≤ budget ∧
    (∀ y∈Ioc (2*H) n, y∈pre)

theorem initial (n budget : ℕ) : AtHeight n n budget := by
  obtain ⟨ys,eq,_⟩ := EndpointMatching.build_follows n n [n]
  change row n = [n]++ys at eq
  exact ⟨[],n,ys,eq,by simp,by omega,by omega,by simp,by intro y m; have := mem_Ioc.mp m; omega⟩

theorem captured {n H budget : ℕ} (state : AtHeight n H budget) :
    (∀ y∈Ioc (2*H) n, y∈row n) ∧ (row n).getLast! ≤ 2*H := by
  obtain ⟨pre,x,tail,eq,_,_,xh,_,used⟩ := state
  constructor
  · exact fun y m => eq ▸ List.mem_append_left _ (used y m)
  · have last : (row n).getLast! = (x::tail).getLast! := by
      rw [eq]
      simp only [List.getLast!_eq_getLast?_getD,List.getLast?_append_of_ne_nil pre (by simp : x::tail ≠ [])]
    let y := (x::tail).getLast!
    have sm : y∈x::tail := mem_last_of_ne_nil (by simp)
    have ym : y∈row n := eq ▸ List.mem_append_right _ sm
    by_cases yn : y≤n
    · by_contra! high
      rw [last] at high
      have early := used y (mem_Ioc.mpr ⟨high,yn⟩)
      have nd := row_nodup n
      rw [eq,List.nodup_append] at nd
      exact nd.2.2 _ early _ sm rfl
    · have bounds := build_bounds (n:=n) (f:=n) (r:=[n])
      by_cases np : 1≤n
      · exact (yn ((bounds (by simp [np]) y ym).2)).elim
      · have zero : n=0 := by omega
        subst n
        simp [OMA.S_oeis_a088643.row,OMA.S_oeis_a088643.build]

/-- If the first-entry estimate can be iterated above H₀, one common finite
interval contains the endpoint and every possible omission of every row. -/
theorem bounded_of_descent (budget : ℕ → ℕ) (H₀ : ℕ)
    (descend : ∀ n H, H₀≤H → AtHeight n H (budget H) →
      ∃ t<H, AtHeight n t (budget t)) (n : ℕ) :
    (∀ y∈Ioc (2*H₀) n, y∈row n) ∧ (row n).getLast! ≤ 2*H₀ := by
  have go (h : ℕ) (state : AtHeight n h (budget h)) :
      ∃ t<H₀, AtHeight n t (budget t) := by
    induction h using Nat.strong_induction_on with
    | h h ih =>
      by_cases below : h<H₀
      · exact ⟨h,below,state⟩
      · obtain ⟨t,th,smaller⟩ := descend n h (by omega) state
        exact ih t th smaller
  obtain ⟨t,small,state⟩ := go n (initial n _)
  obtain ⟨covered,last⟩ := captured state
  refine ⟨?_,by omega⟩
  intro y m
  obtain ⟨lo,hi⟩ := mem_Ioc.mp m
  exact covered y (mem_Ioc.mpr ⟨by omega,hi⟩)

#print axioms bounded_of_descent
end RocheRestart.RestartDescent
