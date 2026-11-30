import PrefixInversions
import RankedHoles

namespace RocheRestart.CrossingBounds
open Finset
open EndpointMatching (Follows)
open PrefixInversions (inversions)

/-- The missing high entries beyond the first D slots each make an inversion
with every visited entry in the initial band. -/
theorem backlog (n t D : ℕ) (S : Finset ℕ) :
    ((Ioc t (t+D)) ∩ S).card * (((Ioc t n) \ S).card-D) ≤ inversions n S := by
  let low := Ioc t (t+D) ∩ S
  let high := Ioc (t+D) n \ S
  have cross := PrefixInversions.cross (n:=n) S low high inter_subset_right (by
    intro l lm u um
    obtain ⟨_,lh⟩ := mem_Ioc.mp (mem_inter.mp lm).1
    obtain ⟨int,free⟩ := mem_sdiff.mp um
    obtain ⟨gt,le⟩ := mem_Ioc.mp int
    exact ⟨by omega,le,free⟩)
  have covered : (Ioc t n \ S) ⊆ Ioc t (t+D) ∪ high := by
    intro u um
    obtain ⟨int,free⟩ := mem_sdiff.mp um
    obtain ⟨tu,un⟩ := mem_Ioc.mp int
    by_cases near : u≤t+D
    · exact mem_union_left _ (mem_Ioc.mpr ⟨tu,near⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by omega,un⟩,free⟩)
  have size := (card_le_card covered).trans (card_union_le ..)
  rw [Nat.card_Ioc] at size
  exact (Nat.mul_le_mul_left low.card (show ((Ioc t n) \ S).card-D ≤ high.card by omega)).trans cross

/-- If an upper candidate survives a segment, each of its neighbors in a
previously fresh band either stays unused, ends the segment, or consumes
one of the higher slots available at the start. -/
theorem survivor {n k m v u x : ℕ} (pre mid : List ℕ)
    (trace : Follows n (pre++[u]) (mid++[x])) (up : 1≤u)
    (mv : m≤v) (vp : 1≤v) (vn : v<n)
    (miss : v∉pre++u::(mid++[x]))
    (fresh : ∀ b∈Ioc k m, b∉pre++[u]) (mn : m≤n) :
    ((Ioc k m).filter fun b => (b+v).Prime).card ≤
      ((Ioc k n) \ (pre++u::(mid++[x])).toFinset).card +
      ((Ioc m n) \ (pre++[u]).toFinset).card + 1 := by
  classical
  let H : Finset ℕ := {v}
  let N := (Ioc k m).filter fun b => (b+v).Prime
  let src := u::mid
  let P := (src.filter (fun b => decide (RankedHoles.sees H m b))).toFinset
  let before := Ioc m n \ (pre++[u]).toFinset
  let after := Ioc k n \ (pre++u::(mid++[x])).toFinset
  have rank := RankedHoles.rank_bound (par:=v%2) H m pre mid up trace (by
    intro h hm
    have eq : h=v := mem_singleton.mp hm
    subst h
    exact ⟨vp,vn,rfl,miss⟩)
  have used : P.card ≤ before.card := by
    have count : P.card ≤ src.countP (fun b => decide (RankedHoles.sees H m b)) := by
      rw [List.countP_eq_length_filter]
      exact List.toFinset_card_le _
    have slots : ((Ioo m n).filter (fun z => z%2=v%2 ∧ z∉pre++[u])) ⊆ before := by
      intro z zm
      obtain ⟨int,_,free⟩ := mem_filter.mp zm
      have ⟨mz,zn⟩ := mem_Ioo.mp int
      exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨mz,zn.le⟩,fun a => free (List.mem_toFinset.mp a)⟩
    exact count.trans ((Nat.le_add_right _ _).trans (rank.trans (card_le_card slots)))
  have cover : N ⊆ (after ∪ P) ∪ {x} := by
    intro b bm
    obtain ⟨band,prime⟩ := mem_filter.mp bm
    obtain ⟨kb,high⟩ := mem_Ioc.mp band
    by_cases last : b=x
    · exact mem_union_right _ (mem_singleton.mpr last)
    apply mem_union_left
    by_cases seen : b∈pre++u::(mid++[x])
    · apply mem_union_right
      have free := fresh b band
      have inm : b∈mid := by
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at seen free
        tauto
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      exact ⟨List.mem_cons_of_mem _ inm,decide_eq_true ⟨v,mem_singleton_self _,mv,prime⟩⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨kb,high.trans mn⟩,fun a => seen (List.mem_toFinset.mp a)⟩)
  have bound := (card_le_card cover).trans (card_union_le ..)
  have two := card_union_le after P
  rw [card_singleton] at bound
  change N.card ≤ after.card + before.card + 1
  omega

#print axioms backlog
#print axioms survivor
end RocheRestart.CrossingBounds
