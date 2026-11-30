import RecordBudget
namespace RocheRestart.DescentObstruction
open OMA.S_oeis_a088643 (row next)
open RocheRestart.RecordBudget (beforeSmaller)
open RocheRestart.PrimeSupply (reserve doubling)

/-- A square-root bound on every first descent would already control the
gap between every sufficiently large pair of consecutive primes. -/
def Slow := ∀ n v, 512≤v → v<n → v∉beforeSmaller n v →
    (n-v)/2+1 < reserve v+(beforeSmaller n v).length/2

lemma first_threshold {n : ℕ} (big : 2≤n) (v : ℕ) (vn : v≤n) (below : topPrime n-n<v) :
    beforeSmaller n v=[n] := by
  obtain ⟨lo,hi,prime,cap⟩ := topPrime_spec n big
  let a := topPrime n-n
  have ap : 1≤a := by dsimp [a];omega
  have an : a<n := by dsimp [a];omega
  have eq : a+n=topPrime n := Nat.sub_add_cancel lo.le
  have move : next n [n]=some a := by
    apply next_of_largest ap an (by simp;omega) (by simpa [eq] using prime)
    intro y bigger yn pr
    simp at pr
    have bound := cap (y+n) pr (by omega)
    omega
  obtain ⟨zs,all,tr⟩ := EndpointMatching.build_follows n (n-1) ([n]++[a])
  have r : row n = n::a::zs := by
    have dec : n=n-1+1 := by omega
    change OMA.S_oeis_a088643.build n n [n]=_
    conv_lhs => arg 2;rw [dec]
    simpa [OMA.S_oeis_a088643.build,move] using all
  simp [beforeSmaller,r,List.takeWhile, vn,show ¬v≤a by dsimp [a];omega]

/-- The conclusion is stronger than the real-square-root form of Andrica's
inequality for these primes. All divisions and square roots here are natural. -/
theorem prime_gap_from_slow (slow : Slow) {p q : ℕ} (large : 1048579≤q)
    (pp : p.Prime) (qp : q.Prime) (pq : p<q) (consecutive : ∀ r, p<r → r<q → ¬r.Prime) :
    q-p ≤ 2*p.sqrt := by
  let n := q/2
  have odd := qp.eq_two_or_odd
  have qn : q=2*n+1 := by dsimp [n];omega
  have big : 512≤n := by omega
  obtain ⟨np,hi,prime,cap⟩ := topPrime_spec n (by omega)
  have peq : topPrime n=p := by
    have pq' : p<2*n := by have := pp.eq_two_or_odd;omega
    exact Nat.le_antisymm (le_of_not_gt (fun h => consecutive _ h (by omega) prime)) (cap p pp pq')
  rw [peq] at np hi prime cap
  let v := p-n+1
  have bounded : (doubling n).card ≤ p-n := by
    have sub : doubling n ⊆ Finset.Ioc n p := by
      intro r m
      obtain ⟨bounds,pr⟩ := Finset.mem_filter.mp m
      obtain ⟨l,h⟩ := Finset.mem_Ioo.mp bounds
      exact Finset.mem_Ioc.mpr ⟨l,cap _ pr h⟩
    simpa using Finset.card_le_card sub
  have supply := (PrimeSupply.sqrt_le_reserve n).trans (PrimeSupply.doubling_reserve n big)
  have raw : 1024≤(2*n).sqrt := Nat.le_sqrt.mpr (by omega)
  have vp : 512≤v := by dsimp [v];omega
  by_cases smallgap : q-p≤2
  · have r : 1≤p.sqrt := Nat.le_sqrt.mpr (by omega)
    omega
  have vn : v<n := by dsimp [v];omega
  have first := first_threshold (n:=n) (by omega) v vn.le (by rw [peq];dsimp [v];omega)
  have bound := slow n v vp vn (by rw [first];simp;omega)
  rw [first] at bound
  simp only [List.length_singleton,Nat.reduceDiv,Nat.add_zero] at bound
  have root : 2≤(2*v).sqrt := Nat.le_sqrt.mpr (by omega)
  have member : 2∈(Finset.Icc 1 (2*v).sqrt).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,root⟩,by decide⟩
  have card := Finset.card_pos.mpr ⟨2,member⟩
  have smallroot := Nat.sqrt_le_sqrt (show 2*v≤p by dsimp [v];omega)
  unfold reserve at bound
  dsimp [v] at vn
  have eqv : v=p-n+1 := rfl
  omega

#print axioms prime_gap_from_slow
end RocheRestart.DescentObstruction
