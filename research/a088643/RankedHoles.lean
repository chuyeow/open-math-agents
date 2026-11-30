import ReflectedHoles
namespace RocheRestart.RankedHoles
open RocheRestart.EndpointMatching (Follows)
open RocheRestart.ReflectedHoles (slot stage_count)

/-- A vertex sees a surviving hole at least as high as the threshold. -/
def sees (H : Finset ℕ) (threshold u : ℕ) : Prop :=
  ∃ h ∈ H, threshold≤h ∧ (u+h).Prime

instance (H : Finset ℕ) (threshold u : ℕ) : Decidable (sees H threshold u) := by
  unfold sees;infer_instance

/-- Fable's rank inequality, for a segment beginning at u and ending at x.
Count sources adjacent to any surviving hole of height at least a. Their
distinct successors and the strictly higher surviving holes occupy disjoint
slots above a. The ending vertex need not be a new record. -/
theorem rank_bound {n par u x : ℕ} (H : Finset ℕ) (a : ℕ) (pre mid : List ℕ)
    (up : 1≤u) (trace : Follows n (pre++[u]) (mid++[x]))
    (holes : ∀ h∈H, 1≤h ∧ h<n ∧ h%2=par ∧ h∉pre++u::(mid++[x])) :
    (u::mid).countP (fun i => decide (sees H a i)) + (H.filter (fun h => a<h)).card ≤
      ((Finset.Ioo a n).filter fun z => z%2=par ∧ z∉pre++[u]).card := by
  let candidates := H.filter fun h => a≤h
  let src := u::mid
  let dst := mid++[x]
  let D := src.toFinset.filter fun i => sees H a i
  let charged := (dst.filter (slot a par)).toFinset
  have trpos {ys r : List ℕ} (tr : Follows n r ys) : ∀ w∈ys, 1≤w := by
    induction ys generalizing r with
    | nil => simp
    | cons z zs ih =>
      intro w wm
      rcases List.mem_cons.mp wm with rfl|wm
      · exact (legal_next tr.1).2.1
      · exact ih tr.2 w wm
  have positive (i) (m : i∈D) : 1 ≤ i := by
    rcases List.mem_cons.mp (List.mem_toFinset.mp (Finset.mem_filter.mp m).1) with rfl|h
    · exact up
    · exact trpos trace _ (List.mem_append_left _ h)
  have touch (i) (m : i∈D) : ∃ h∈candidates, (i+h).Prime := by
    obtain ⟨h,hm,lower,prime⟩ := (Finset.mem_filter.mp m).2
    exact ⟨h,Finset.mem_filter.mpr ⟨hm,lower⟩,prime⟩
  have count := ReflectedHoles.adjacent_count candidates D positive touch mid pre u trace (by
    intro h m
    obtain ⟨mem,lower⟩ := Finset.mem_filter.mp m
    obtain ⟨pos,hi,par,free⟩ := holes h mem
    exact ⟨pos,hi,lower,par,free⟩)
  have countEq : src.countP (fun i => decide (i∈D)) = src.countP (fun i => decide (sees H a i)) := by
    apply List.countP_congr
    intro i mem;simp [D,mem]
  obtain ⟨nd,fresh⟩ := ReflectedHoles.trace_fresh n _ _ trace
  have cc : charged.card = dst.countP (slot a par) := by
    rw [List.countP_eq_length_filter];exact List.toFinset_card_of_nodup (nd.filter _)
  let high := H.filter (fun h => a<h)
  have dis : Disjoint charged high := by
    apply Finset.disjoint_left.mpr
    intro z zm hm
    have d := (List.mem_filter.mp (List.mem_toFinset.mp zm)).1
    exact (holes _ (Finset.mem_filter.mp hm).1).2.2.2 (by simp [dst] at d;simpa using Or.inr (Or.inr d))
  have cover : charged∪high ⊆ (Finset.Ioo a n).filter (fun z => z%2=par ∧ z∉pre++[u]) := by
    intro z zm
    rcases Finset.mem_union.mp zm with m|m
    · obtain ⟨d,isSlot⟩ := List.mem_filter.mp (List.mem_toFinset.mp m)
      obtain ⟨az,zp⟩ := of_decide_eq_true (show decide (a<z ∧ z%2=par)=true from isSlot)
      obtain ⟨zn,free⟩ := fresh _ d
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨az,zn⟩,zp,free⟩
    · obtain ⟨hm,az⟩ := Finset.mem_filter.mp m
      obtain ⟨_,zn,zp,free⟩ := holes _ hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨az,zn⟩,zp,by
        intro old;apply free;simpa [dst,List.append_assoc] using List.mem_append_left dst old⟩
  have capacity := Finset.card_le_card cover
  rw [Finset.card_union_of_disjoint dis] at capacity
  change src.countP _ ≤ dst.countP _ at count
  rw [countEq,←cc] at count
  change src.countP _+high.card ≤ _
  omega

#print axioms rank_bound
end RocheRestart.RankedHoles
