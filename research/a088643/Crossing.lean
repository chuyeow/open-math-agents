import Vacancies

namespace RocheRestart.Crossing
open RocheRestart.Vacancies

private lemma discrepancy {s t : Finset ℕ} (d : Apart s t) :
    ∃ x, (x∈s ↔ x∉t) ∧ ∀ w, w≠x → (w∈s ↔ w∈t) := by
  rcases d with ⟨x,no,rfl⟩|⟨x,no,rfl⟩ <;>
    exact ⟨x,by simp [no],by intro w diff;simp [diff]⟩

/-- Two shadow runs disagree exactly at the endpoints of the next edge.
Every state one vertex away from each shadow becomes the same state when
that edge is processed. -/
theorem common_after_edge (k t : Finset ℕ) {a b : ℕ} (na : a∉k) (nb : b∉k) (ab : a≠b)
    (l : Apart t (insert a k)) (r : Apart t (insert b k)) :
    consume (a,b) t=k := by
  obtain ⟨p,pflip,pkeep⟩ := discrepancy l
  obtain ⟨q,_,qkeep⟩ := discrepancy r
  have apq : a=p ∨ a=q := by
    by_contra! no
    have I := pkeep a no.1
    have J := qkeep a no.2
    simp [na,ab] at I J
    contradiction
  have bpq : b=p ∨ b=q := by
    by_contra! no
    have I := pkeep b no.1
    have J := qkeep b no.2
    simp [nb,ab.symm] at I J
    contradiction
  have pp : p=a ∨ p=b := by rcases apq with h|h <;> rcases bpq with j|j <;> grind
  have same : a∈t ↔ b∈t := by
    rcases pp with rfl|rfl
    · have := pkeep b ab.symm
      simp [ab.symm,nb] at this
      simp at pflip
      tauto
    · have := pkeep a ab
      simp at this
      simp [ab.symm,nb] at pflip
      tauto
  ext w
  by_cases hit : a∈t
  · have hit' := same.mp hit
    simp only [consume,if_pos (And.intro hit hit'),Finset.mem_erase]
    by_cases wa : w=a
    · subst w;simp [na]
    by_cases wb : w=b
    · subst w;simp [nb]
    have m := pkeep w (by grind)
    simpa [wa,wb] using m
  · simp only [consume,hit,false_and,if_false]
    by_cases wa : w=a
    · subst w;simp [hit,na]
    by_cases wb : w=b
    · subst w
      have no : b∉t := fun bm => hit (same.mpr bm)
      simp [no,nb]
    simpa [wa] using pkeep w (by grind)

/-- A crossing of the two single-deletion runs at any point in the edge scan
repairs the double deletion, including when the two final vacancies have
composite sum. -/
theorem repair_at_crossing (pre post : List Edge) {s k : Finset ℕ} {a b x y : ℕ}
    (edges : ∀ e∈pre, e.1≠e.2) (na : a∉k) (nb : b∉k) (ab : a≠b)
    (xm : x∈s) (ym : y∈s) (xy : x≠y)
    (first : scan pre (s.erase x)=insert a k) (second : scan pre (s.erase y)=insert b k) :
    scan (pre ++ (a,b)::post) ((s.erase x).erase y) = scan (pre ++ (a,b)::post) s := by
  have adj (u : Finset ℕ) (z : ℕ) (m : z∈u) : Apart (u.erase z) u :=
    Or.inl ⟨z,Finset.notMem_erase _ _,(Finset.insert_erase m).symm⟩
  have bx := scan_apart pre edges (apart_symm (adj s x xm))
  have by' := scan_apart pre edges (apart_symm (adj s y ym))
  have dx := scan_apart pre edges (adj (s.erase x) y (Finset.mem_erase.mpr ⟨xy.symm,ym⟩))
  have dy := scan_apart pre edges (adj (s.erase y) x (Finset.mem_erase.mpr ⟨xy,xm⟩))
  rw [Finset.erase_right_comm (a:=y) (b:=x)] at dy
  rw [first] at bx dx
  rw [second] at by' dy
  have base := common_after_edge k _ na nb ab bx by'
  have both := common_after_edge k _ na nb ab dx dy
  simp only [scan,List.foldl_append,List.foldl_cons]
  exact congrArg (scan post) (both.trans base.symm)

#print axioms repair_at_crossing
end RocheRestart.Crossing
