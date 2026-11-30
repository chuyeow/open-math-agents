import NeighborBudget

namespace RocheRestart.ReflectedHoles
open OMA.S_oeis_a088643 (row next)
open RocheRestart.EndpointMatching (Follows build_follows)

def reflections (P H : Finset ℕ) : Finset ℕ :=
  P.biUnion fun p => H.image (fun h => p-h)

/-- Reflecting the holes across every available prime gives at least this many
different lower vertices. The differences of naturals must have no truncation. -/
lemma reflection_size (P H : Finset ℕ) (hp : P.Nonempty) (hh : H.Nonempty)
    (ordered : ∀ p ∈ P, ∀ h ∈ H, h ≤ p) :
    P.card + H.card ≤ (reflections P H).card+1 := by
  let p := P.min' hp
  let h := H.min' hh
  have pm : p ∈ P := P.min'_mem hp
  have hm : h ∈ H := H.min'_mem hh
  let a := H.image fun i => p-i
  let b := P.image fun j => j-h
  have ac : a.card=H.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj eq
    have := ordered _ pm _ hi
    have := ordered _ pm _ hj
    change p-i=p-j at eq
    omega
  have bc : b.card=P.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj eq
    have := ordered _ hi _ hm
    have := ordered _ hj _ hm
    change i-h=j-h at eq
    omega
  have incl : a ∪ b ⊆ reflections P H := by
    intro x hx
    rcases Finset.mem_union.mp hx with m|m
    · exact Finset.mem_biUnion.mpr ⟨p,pm,m⟩
    · obtain ⟨j,jm,rfl⟩ := Finset.mem_image.mp m
      exact Finset.mem_biUnion.mpr ⟨j,jm,Finset.mem_image.mpr ⟨h,hm,rfl⟩⟩
  have meet : a ∩ b ⊆ {p-h} := by
    intro x hx
    obtain ⟨l,r⟩ := Finset.mem_inter.mp hx
    obtain ⟨i,im,ei⟩ := Finset.mem_image.mp l
    obtain ⟨j,jm,ej⟩ := Finset.mem_image.mp r
    have hi : h ≤ i := H.min'_le _ im
    have pj : p ≤ j := P.min'_le _ jm
    change p-i=x at ei
    change j-h=x at ej
    exact Finset.mem_singleton.mpr (by omega)
  have small := Finset.card_le_card meet
  rw [Finset.card_singleton] at small
  have total := Finset.card_union_add_card_inter a b
  have big := Finset.card_le_card incl
  omega

def slot (a parity z : ℕ) := decide (a<z ∧ z%2=parity)

/-- A newly visited neighbor of a surviving hole must immediately spend a
larger slot of the same parity as that hole. -/
private lemma one_charge {n a parity u z : ℕ} {pre : List ℕ} {H D : Finset ℕ}
    (up : 1 ≤ u) (hu : u ∈ D) (touch : ∀ i ∈ D, ∃ h ∈ H, (i+h).Prime)
    (holes : ∀ h ∈ H, 1 ≤ h ∧ h < n ∧ a ≤ h ∧ h%2=parity ∧ h ∉ pre++[u,z])
    (move : next n (pre++[u])=some z) : slot a parity z=true := by
  obtain ⟨h,hm,prime⟩ := touch _ hu
  obtain ⟨pos,hi,lo,hy,free⟩ := holes _ hm
  have old : h ∉ pre++[u] := by
    intro m
    exact free (by simpa only [List.append_assoc,List.cons_append,List.nil_append]
      using List.mem_append_left [z] m)
  obtain ⟨y,chosen,ge⟩ := next_ge_candidate (n:=n) pos hi old (by simpa [Nat.add_comm] using prime)
  have eq := Option.some.inj (chosen.symm.trans move)
  have ⟨_,zp,zu,edge⟩ := legal_next move
  have e : (z+u).Prime := by simpa using edge
  have uz : u ≠ z := by rintro rfl;exact zu (by simp)
  have hz : h ≠ z := by rintro rfl;exact free (by simp)
  have uPos := prime.eq_two_or_odd
  have zPos := e.eq_two_or_odd
  have uh : u ≠ h := by rintro rfl;exact free (by simp)
  apply decide_eq_true
  omega

lemma adjacent_count {n a parity x : ℕ} (H D : Finset ℕ)
    (pos : ∀ u ∈ D, 1 ≤ u) (touch : ∀ u ∈ D, ∃ h ∈ H, (u+h).Prime)
    (mid : List ℕ) (pre : List ℕ) (u : ℕ)
    (trace : Follows n (pre++[u]) (mid++[x]))
    (holes : ∀ h ∈ H, 1 ≤ h ∧ h < n ∧ a ≤ h ∧ h%2=parity ∧ h ∉ pre++u::(mid++[x])) :
    (u::mid).countP (fun i => decide (i ∈ D)) ≤ (mid++[x]).countP (slot a parity) := by
  induction mid generalizing pre u with
  | nil =>
    have imp (m : u ∈ D) := one_charge (pos _ m) m touch holes trace.1
    by_cases m : u ∈ D
    · simp [m,imp m]
    · simp [m]
  | cons z zs ih =>
    have short (h) (hm : h ∈ H) : 1 ≤ h ∧ h<n ∧ a≤h ∧ h%2=parity ∧ h ∉ pre++[u,z] := by
      obtain ⟨p,b,l,r,free⟩ := holes _ hm
      refine ⟨p,b,l,r,?_⟩
      simp only [List.mem_append,List.mem_cons] at *
      tauto
    have imp (m : u ∈ D) := one_charge (pos _ m) m touch short trace.1
    have tail := ih (pre++[u]) z trace.2 (by simpa [List.append_assoc] using holes)
    simp only [List.cons_append,List.countP_cons] at tail ⊢
    by_cases m : u ∈ D
    · simp [m,imp m] at tail ⊢; omega
    · simp [m] at tail ⊢; omega

theorem stage_count {n a parity x : ℕ} (H D : Finset ℕ)
    (pos : ∀ u ∈ D, 1 ≤ u) (touch : ∀ u ∈ D, ∃ h ∈ H, (u+h).Prime)
    (pre mid : List ℕ) (trace : Follows n pre (mid++[x]))
    (holes : ∀ h ∈ H, 1 ≤ h ∧ h<n ∧ a≤h ∧ h%2=parity ∧ h ∉ pre++(mid++[x]))
    (low : x ≤ a) :
    mid.countP (fun i => decide (i ∈ D)) ≤ mid.countP (slot a parity) := by
  cases mid with
  | nil => simp
  | cons u zs =>
    have h := adjacent_count H D pos touch zs pre u trace.2 holes
    have small : slot a parity x=false := by simp [slot,not_lt.mpr low]
    rw [List.countP_append] at h
    simp only [List.countP_singleton,small,Bool.false_eq_true,if_false,Nat.add_zero] at h
    exact h.trans (by simp [List.countP_cons])

lemma trace_fresh (n : ℕ) (zs pre : List ℕ) (tr : Follows n pre zs) :
    zs.Nodup ∧ ∀ u ∈ zs, u<n ∧ u ∉ pre := by
  induction zs generalizing pre with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨zn,_,fresh,_⟩ := legal_next tr.1
    obtain ⟨nd,rest⟩ := ih (pre++[z]) tr.2
    refine ⟨List.nodup_cons.mpr ⟨fun m => (rest _ m).2 (by simp),nd⟩,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|m
    · exact ⟨zn,fresh⟩
    · exact ⟨(rest _ m).1,fun old => (rest _ m).2 (List.mem_append_left _ old)⟩

def available (n a parity : ℕ) (pre : List ℕ) :=
  (Finset.Ico a n).filter fun z => z % 2=parity ∧ z ∉ pre

/-- Each reflected source which was processed and each surviving hole use
disjoint slots. This form allows different lower bounds on the reflection
set, including bounds obtained by separating residue classes. -/
theorem charged_sources {n a parity x : ℕ} (D H : Finset ℕ)
    (edge : ∀ u∈D, 1≤u ∧ ∃ h∈H, (u+h).Prime)
    (pre mid : List ℕ) (trace : Follows n pre (mid++[x]))
    (holes : ∀ h∈H, 1≤h ∧ h<n ∧ a≤h ∧ h%2=parity ∧ h∉pre++(mid++[x]))
    (low : x≤a) :
    D.card + H.card ≤ (available n a parity pre).card+(D \ mid.toFinset).card := by
  have ledger := stage_count H D (fun u m => (edge u m).1) (fun u m => (edge u m).2)
    pre mid trace holes low
  obtain ⟨nodup,fresh⟩ := trace_fresh n _ _ trace
  have nd := (List.nodup_append.mp nodup).1
  let used := (mid.filter (slot a parity)).toFinset
  have eqD : (mid.filter (fun i => decide (i ∈ D))).toFinset = D ∩ mid.toFinset := by
    ext u;simp [and_comm]
  have counted : (D ∩ mid.toFinset).card ≤ used.card := by
    unfold used
    rw [←eqD,List.toFinset_card_of_nodup (nd.filter _),List.toFinset_card_of_nodup (nd.filter _)]
    simpa only [List.countP_eq_length_filter] using ledger
  have disjoint : Disjoint H used := by
    apply Finset.disjoint_left.mpr
    intro u hm m
    obtain ⟨um,_⟩ := List.mem_filter.mp (List.mem_toFinset.mp m)
    exact (holes _ hm).2.2.2.2 (by simp [um])
  have incl : H ∪ used ⊆ available n a parity pre := by
    intro u hu
    apply Finset.mem_filter.mpr
    rcases Finset.mem_union.mp hu with hm|m
    · obtain ⟨_,hi,lo,r,free⟩ := holes _ hm
      exact ⟨Finset.mem_Ico.mpr ⟨lo,hi⟩,r,fun seen => free (List.mem_append_left _ seen)⟩
    · obtain ⟨um,sl⟩ := List.mem_filter.mp (List.mem_toFinset.mp m)
      obtain ⟨hi,old⟩ := fresh _ (List.mem_append_left _ um)
      have ⟨lo,r⟩ := of_decide_eq_true (show decide (a<u ∧ u%2=parity)=true from sl)
      exact ⟨Finset.mem_Ico.mpr ⟨lo.le,hi⟩,r,old⟩
  have capacity := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint disjoint] at capacity
  have split := Finset.card_sdiff_add_card_inter D mid.toFinset
  omega

/-- If H upper holes of one parity survive a descent, the sum of twice their
number and the number of shared primes is bounded by the original upper
supply plus the number of reflected lower vertices that escape that descent. -/
theorem surviving_holes {n a parity x : ℕ} (P H : Finset ℕ)
    (hp : P.Nonempty) (hh : H.Nonempty) (prime : ∀ p ∈ P, p.Prime)
    (order : ∀ p ∈ P, ∀ h ∈ H, h<p)
    (pre mid : List ℕ) (trace : Follows n pre (mid++[x]))
    (holes : ∀ h ∈ H, 1 ≤ h ∧ h<n ∧ a≤h ∧ h%2=parity ∧ h ∉ pre++(mid++[x]))
    (low : x ≤ a) :
    P.card + 2*H.card ≤ (available n a parity pre).card +
      (reflections P H \ mid.toFinset).card + 1 := by
  let D := reflections P H
  have edge (u) (m : u ∈ D) : 1 ≤ u ∧ ∃ h ∈ H, (u+h).Prime := by
    obtain ⟨p,pm,f⟩ := Finset.mem_biUnion.mp m
    obtain ⟨h,hm,eq⟩ := Finset.mem_image.mp f
    have lt := order _ pm _ hm
    change p-h=u at eq
    exact ⟨by omega,h,hm,by simpa only [show u+h=p by omega] using prime p pm⟩
  have ledger := charged_sources D H edge pre mid trace holes low
  have scale := reflection_size P H hp hh (fun p pm h hm => (order p pm h hm).le)
  change P.card + H.card ≤ D.card+1 at scale
  change P.card + 2*H.card ≤ _ + (D \ mid.toFinset).card + 1
  omega

#print axioms surviving_holes

/-- A convenient version for a band [a,b] of upper holes and a lower window
[L,U] which was fresh at the earlier prefix. Every prime in [b+L,a+U]
reflects every hole into that window. -/
theorem window_bound {n a b L U parity x : ℕ} (H : Finset ℕ) (hh : H.Nonempty)
    (pre mid : List ℕ) (trace : Follows n pre (mid++[x])) (pos : 1 ≤ L)
    (fresh : ∀ i ∈ Finset.Icc L U, i ∉ pre)
    (holes : ∀ h ∈ H, 1 ≤ h ∧ h<n ∧ a≤h ∧ h≤b ∧ h%2=parity ∧ h ∉ pre++(mid++[x]))
    (low : x ≤ a)
    (primes : ((Finset.Icc (b+L) (a+U)).filter Nat.Prime).Nonempty) :
    ((Finset.Icc (b+L) (a+U)).filter Nat.Prime).card + 2*H.card ≤
      (available n a parity pre).card + (Finset.Icc L U \ (pre++mid).toFinset).card + 1 := by
  let P := (Finset.Icc (b+L) (a+U)).filter Nat.Prime
  have diff {p h} (pm : p ∈ P) (hm : h ∈ H) : h<p ∧ p-h ∈ Finset.Icc L U := by
    obtain ⟨bounds,_⟩ := Finset.mem_filter.mp pm
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp bounds
    obtain ⟨_,_,lower,upper,_⟩ := holes _ hm
    exact ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have count := surviving_holes P H primes hh (fun _ m => (Finset.mem_filter.mp m).2)
    (fun _ p _ h => (diff p h).1) pre mid trace (by
      intro h hm
      obtain ⟨hp,hn,ha,_,par,free⟩ := holes _ hm
      exact ⟨hp,hn,ha,par,free⟩) low
  have incl : reflections P H \ mid.toFinset ⊆ Finset.Icc L U \ (pre++mid).toFinset := by
    intro i mem
    obtain ⟨refl,missing⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨p,pm,f⟩ := Finset.mem_biUnion.mp refl
    obtain ⟨h,hm,rfl⟩ := Finset.mem_image.mp f
    have interval := (diff pm hm).2
    exact Finset.mem_sdiff.mpr ⟨interval,by simpa using And.intro (fresh _ interval) (by simpa using missing)⟩
  have := Finset.card_le_card incl
  change P.card + 2*H.card ≤ _
  omega

#print axioms window_bound
end RocheRestart.ReflectedHoles
