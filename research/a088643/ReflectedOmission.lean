import UpperTail

namespace RocheRestart.ReflectedOmission
open OMA.S_oeis_a088643 (row)
open RocheRestart.EndpointMatching (successor)

/-- If a missing v has a completely covered interval below it, each prime
between v and v+k forces a separate larger successor of the parity of v. -/
theorem covered_below {n k v : ℕ} (kp : 1≤k) (kv : k≤v) (vn : v<n)
    (miss : v∉row n) (below : ∀ u, 1≤u → u<k → u∈row n) :
    ((Finset.Ioo v (v+k)).filter Nat.Prime).card ≤ (n-1-v)/2 := by
  let t := (row n).getLast!
  have root : n∈row n := mem_build (n:=n) (r:=[n]) (f:=n) (by simp)
  have tm : t∈row n := mem_last_of_ne_nil (List.ne_nil_of_mem root)
  obtain ⟨tp,tn⟩ := build_bounds (n:=n) (r:=[n]) (f:=n) (by simp;omega) _ tm
  have ne : t≠n := by
    intro eq
    have m := NeighborBudget.endpoint_after_neighbor (n:=n) (t:=n) (by omega) le_rfl eq
    exact m (NeighborBudget.start_in_before n)
  let P := (Finset.Ioo v (v+k)).filter Nat.Prime
  have allocation (p) (mem : p∈P) :
      p-v∈(row n).dropLast ∧ v<successor n (p-v) ∧ successor n (p-v)<n ∧
      successor n (p-v)%2=v%2 := by
    obtain ⟨b,pr⟩ := Finset.mem_filter.mp mem
    obtain ⟨pl,ph⟩ := Finset.mem_Ioo.mp b
    have up : 1≤p-v := by omega
    have low : p-v<k := by omega
    have edge : (p-v+v).Prime := by rwa [Nat.sub_add_cancel pl.le]
    have visited := NeighborBudget.processed_of_missing (below _ up low) (by omega) vn miss edge
    obtain ⟨zp,zn,ze,zm,_,skip⟩ := EndpointMatching.successor_constraints tp (by omega) rfl visited
    have high := skip v (by omega) vn miss edge
    have pa := ze.eq_two_or_odd
    have pb := edge.eq_two_or_odd
    exact ⟨visited,high,zn,by omega⟩
  suffices size : P.card ≤ (Finset.Icc 1 ((n-1-v)/2)).card by simpa using size
  apply Finset.card_le_card_of_injOn (fun p => (successor n (p-v)-v)/2)
  · intro p m
    obtain ⟨_,hi,ub,par⟩ := allocation p m
    apply Finset.mem_Icc.mpr
    change 1≤(successor n (p-v)-v)/2 ∧ (successor n (p-v)-v)/2≤(n-1-v)/2
    omega
  · intro p pm q qm eq
    obtain ⟨first,ph,_,pp⟩ := allocation p pm
    obtain ⟨second,qh,_,qp⟩ := allocation q qm
    change (successor n (p-v)-v)/2=(successor n (q-v)-v)/2 at eq
    have same := EndpointMatching.successor_injective first second (by omega)
    have pl := (Finset.mem_Ioo.mp (Finset.mem_filter.mp pm).1).1
    have ql := (Finset.mem_Ioo.mp (Finset.mem_filter.mp qm).1).1
    omega

/-- Any least omission k in the initial upper band, together with its
missing reflected partner p-k, imposes a prime-count inequality at that
partner. The right side only counts slots closer to the top of the row. -/
theorem mirror_budget {n k : ℕ} (big : 2≤n) (kp : 1≤k) (kn : k≤n)
    (lower : topPrime n-n≤k) (miss : k∉row n)
    (below : ∀ u, 1≤u → u<k → u∈row n) :
    ((Finset.Ioo (topPrime n-k) (topPrime n)).filter Nat.Prime).card ≤
      (k-(topPrime n-n)-1)/2 := by
  obtain ⟨np,pn,pr,cap⟩ := topPrime_spec n big
  let h := topPrime n-k
  have hp : 1≤h := by dsimp [h];omega
  have hn : h≤n := by dsimp [h];omega
  have eq : k+h=topPrime n := by dsimp [h];omega
  have missingH : h∉row n := fun old => miss ((top_pair kp kn hp hn pr eq cap).mpr old)
  have kn' : k≤h := by
    by_contra! lt
    exact missingH (below _ hp lt)
  have ne : h≠n := by
    intro same;rw [same] at missingH
    exact missingH (mem_build (n:=n) (r:=[n]) (f:=n) (by simp))
  have bill := covered_below kp kn' (by omega) missingH below
  rw [show h+k=topPrime n by omega] at bill
  have width : n-1-h=k-(topPrime n-n)-1 := by dsimp [h];omega
  rwa [width] at bill

/-- For the whole upper band it suffices to compare the final prime gap
with the total number of primes in (n,2n). The same set of primes pays for
every possible position of the least omission. -/
theorem upper_band_covered {n : ℕ} (big : 2≤n)
    (density : 2*n-topPrime n ≤ 4*((PrimeSupply.doubling n).card-1))
    (low : ∀ u, 1≤u → u<topPrime n-n → u∈row n) :
    (row n).toFinset=Finset.Icc 1 n := by
  obtain ⟨np,pn,pr,cap⟩ := topPrime_spec n big
  let p := topPrime n
  have pm : p∈PrimeSupply.doubling n := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨np,pn⟩,pr⟩
  have size := Finset.card_erase_add_one pm
  ext k
  simp only [List.mem_toFinset,Finset.mem_Icc]
  constructor
  · exact build_bounds (n:=n) (r:=[n]) (f:=n) (by simp;omega) k
  · induction k using Nat.strong_induction_on with
    | h k ih =>
      rintro ⟨kp,kn⟩
      by_cases below : k<p-n
      · exact low k kp below
      by_contra missing
      have earlier (u) (pos : 1≤u) (lt : u<k) : u∈row n := ih u lt ⟨pos,by omega⟩
      have bill := mirror_budget big kp kn (by omega) missing earlier
      let h := p-k
      have pmin : n<p := np
      have hpos : 1≤h := by dsimp [h];omega
      have hb : h≤n := by dsimp [h];omega
      have eq : k+h=p := by dsimp [h];omega
      have hole : h∉row n := fun m => missing ((top_pair kp kn hpos hb pr eq cap).mpr m)
      have kh : k≤h := by by_contra! lt;exact hole (earlier _ hpos lt)
      have sub : (PrimeSupply.doubling n).erase p ⊆ (Finset.Ioo h p).filter Nat.Prime := by
        intro q m
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp m
        obtain ⟨bounds,prime⟩ := Finset.mem_filter.mp mem
        obtain ⟨nq,hi⟩ := Finset.mem_Ioo.mp bounds
        have qp : q≤p := cap _ prime hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,prime⟩
      change ((Finset.Ioo h p).filter Nat.Prime).card ≤ (k-(p-n)-1)/2 at bill
      change 2*n-p ≤ 4*((PrimeSupply.doubling n).card-1) at density
      have charge := (Finset.card_le_card sub).trans bill
      have lt : p<2*n := pn
      omega

#print axioms mirror_budget
#print axioms upper_band_covered
end RocheRestart.ReflectedOmission
