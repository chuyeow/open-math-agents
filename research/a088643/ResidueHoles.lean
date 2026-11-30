import ReflectedHoles

namespace RocheRestart.ResidueHoles
open Finset
open RocheRestart.ReflectedHoles (reflections available)
open RocheRestart.EndpointMatching (Follows)

/-- If all holes share one residue, reflected neighborhoods from distinct
prime residues are disjoint. Each occupied prime residue contributes a
separate copy of the additive gain from the holes. -/
theorem reflected_residues (P H : Finset ℕ) (m b : ℕ)
    (hh : H.Nonempty) (congruent : ∀ h∈H, h%m=b)
    (ordered : ∀ p∈P, ∀ h∈H, h≤p) :
    P.card + (P.image (fun p => p%m)).card * (H.card-1) ≤ (reflections P H).card := by
  let I := P.image (fun p => p%m)
  let F := fun r => P.filter (fun p => p%m=r)
  let D := fun r => reflections (F r) H
  have split : (I : Set ℕ).PairwiseDisjoint D := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro u a c
    obtain ⟨p,pm,k⟩ := Finset.mem_biUnion.mp a
    obtain ⟨q,qm,l⟩ := Finset.mem_biUnion.mp c
    obtain ⟨h,hm,he⟩ := Finset.mem_image.mp k
    obtain ⟨z,zm,ze⟩ := Finset.mem_image.mp l
    obtain ⟨pIn,pi⟩ := Finset.mem_filter.mp pm
    obtain ⟨qIn,qj⟩ := Finset.mem_filter.mp qm
    have hp := ordered _ pIn _ hm
    have zq := ordered _ qIn _ zm
    change p-h=u at he
    change q-z=u at ze
    have ep : u+h=p := by omega
    have eq : u+z=q := by omega
    have same : p%m=q%m := by rw [←ep,←eq,Nat.add_mod,Nat.add_mod u z,congruent _ hm,congruent _ zm]
    exact ne (pi.symm.trans (same.trans qj))
  have included : I.biUnion D ⊆ reflections P H := by
    intro u mem
    obtain ⟨r,_,x⟩ := Finset.mem_biUnion.mp mem
    obtain ⟨p,pm,orig⟩ := Finset.mem_biUnion.mp x
    exact Finset.mem_biUnion.mpr ⟨p,(Finset.mem_filter.mp pm).1,orig⟩
  have part : P.card=∑ r∈I, (F r).card :=
    Finset.card_eq_sum_card_fiberwise (fun p pm => Finset.mem_image_of_mem _ pm)
  have each (r) (rm : r∈I) : (F r).card+(H.card-1) ≤ (D r).card := by
    obtain ⟨p,pm,e⟩ := Finset.mem_image.mp rm
    have fm : (F r).Nonempty := ⟨p,Finset.mem_filter.mpr ⟨pm,e⟩⟩
    have count := ReflectedHoles.reflection_size (F r) H fm hh (fun p m => ordered p (Finset.mem_filter.mp m).1)
    have pos := Finset.card_pos.mpr hh
    change _ ≤ (reflections (F r) H).card
    omega
  calc
    _ = ∑ r∈I, ((F r).card+(H.card-1)) := by rw [Finset.sum_add_distrib,←part];simp [I]
    _ ≤ ∑ r∈I, (D r).card := Finset.sum_le_sum each
    _ = (I.biUnion D).card := (Finset.card_biUnion split).symm
    _ ≤ _ := Finset.card_le_card included

/-- Rank-by-rank this bound may be applied to any homogeneous subset of
surviving holes. It strengthens the one-interval count when the primes
occupy several residues and several holes survive. -/
theorem segment_bound {n a par x : ℕ} (P H : Finset ℕ) (m b : ℕ)
    (hh : H.Nonempty) (congruent : ∀ h∈H, h%m=b)
    (primes : ∀ p∈P, p.Prime) (ordered : ∀ p∈P, ∀ h∈H, h<p)
    (pre mid : List ℕ) (trace : Follows n pre (mid++[x]))
    (holes : ∀ h∈H, 1≤h ∧ h<n ∧ a≤h ∧ h%2=par ∧ h∉pre++(mid++[x]))
    (low : x≤a) :
    P.card+(P.image (fun p => p%m)).card*(H.card-1)+H.card ≤
     (available n a par pre).card + (reflections P H \ mid.toFinset).card := by
  have many := reflected_residues P H m b hh congruent (fun p pm h hm => (ordered p pm h hm).le)
  have ledger := ReflectedHoles.charged_sources (reflections P H) H (by
    intro u mem
    obtain ⟨p,pm,refl⟩ := Finset.mem_biUnion.mp mem
    obtain ⟨h,hm,eq⟩ := Finset.mem_image.mp refl
    change p-h=u at eq
    have bound := ordered p pm h hm
    exact ⟨by omega,h,hm,by simpa [show u+h=p by omega] using primes p pm⟩)
    pre mid trace holes low
  omega

#print axioms segment_bound
end RocheRestart.ResidueHoles
