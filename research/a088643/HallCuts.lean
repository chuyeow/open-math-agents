import FirstCut

namespace RocheRestart.HallCuts
open Finset

def neighbors (odds evens : Finset ℕ) : Finset ℕ :=
  odds.filter (fun o => ∃ e∈evens, (o+e).Prime)

def expands (odds evens : Finset ℕ) : Prop :=
  ∀ T⊆evens, T.Nonempty → T.card < (neighbors odds T).card

/-- A deletion from each side destroys strict Hall expansion precisely when
one of the previously tight sets avoids the deleted even vertex and sees
the deleted odd one. -/
theorem deletion {O E : Finset ℕ} (old : expands O E) (o e : ℕ) :
    expands (O.erase o) (E.erase e) ↔
      ∀ T⊆E, T.Nonempty → (neighbors O T).card=T.card+1 →
        o∈neighbors O T → e∈T := by
  have trim (T : Finset ℕ) : neighbors (O.erase o) T=(neighbors O T).erase o := by
    ext v
    simp [neighbors,and_assoc]
  constructor
  · intro remaining T sub nonempty tight see
    by_contra avoids
    have inside : T⊆E.erase e := fun v m => mem_erase.mpr ⟨fun eq => avoids (eq ▸ m),sub m⟩
    have bound := remaining T inside nonempty
    rw [trim,card_erase_of_mem see,tight] at bound
    omega
  · intro hit T sub nonempty
    have inE : T⊆E := sub.trans (erase_subset ..)
    have bound := old T inE nonempty
    rw [trim]
    by_cases seen : o∈neighbors O T
    · rw [card_erase_of_mem seen]
      have slack : (neighbors O T).card≠T.card+1 := by
        intro exactSize
        exact (notMem_erase e E) (sub (hit T inE nonempty exactSize seen))
      omega
    · simpa [erase_eq_of_notMem seen] using bound

#print axioms deletion
end RocheRestart.HallCuts
