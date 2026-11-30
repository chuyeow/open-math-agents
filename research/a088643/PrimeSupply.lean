import NeighborBudget

namespace RocheRestart.PrimeSupply
open Nat Finset
open RocheRestart.NeighborBudget (lowerNeighbors beforeNeighbor upperSlots freshNeighbors)

/-- Primes in a doubling interval, excluding both endpoints. -/
def doubling (n : ℕ) := (Ioo n (2*n)).filter Nat.Prime

private lemma small_count (k : ℕ) :
    ((Icc 1 k).filter Nat.Prime).card ≤ k/2+1 := by
  let f (p : ℕ) := if p=2 then 0 else p/2
  have bound : ((Icc 1 k).filter Nat.Prime).card ≤ (range (k/2+1)).card := by
    apply card_le_card_of_injOn f
    · intro p m
      obtain ⟨b,_⟩ := mem_filter.mp m
      have := (mem_Icc.mp b).2
      simp only [f,mem_coe,mem_range];split <;> omega
    · intro a am b bm eq
      have ap := (mem_filter.mp am).2
      have bp := (mem_filter.mp bm).2
      have pa := ap.eq_two_or_odd
      have pb := bp.eq_two_or_odd
      have := ap.one_lt
      have := bp.one_lt
      simp only [f] at eq
      split_ifs at eq <;> omega
  simpa using bound

/-- Slots left after allocating one to each small prime in the binomial bound. -/
def reserve (n : ℕ) := (2*n).sqrt + 1 - ((Icc 1 (2*n).sqrt).filter Nat.Prime).card

theorem sqrt_le_reserve (n : ℕ) : (2*n).sqrt/2 ≤ reserve n := by
  have bound := small_count (2*n).sqrt
  unfold reserve
  omega

def smallPrimes (n : ℕ) := ((Icc 1 (2*n).sqrt).filter Nat.Prime).card

theorem central_bound (n : ℕ) (hn : 3≤n) :
    n.centralBinom ≤ (2*n)^(smallPrimes n+(doubling n).card) * 4^(2*n/3) := by
  let S := (range (2*n+1)).filter Nat.Prime
  let f := fun p => p ^ n.centralBinom.factorization p
  let exceptional := fun p => p ≤ (2*n).sqrt ∨ n<p
  have prod : n.centralBinom = ∏ p ∈ S, f p := by
    rw [← Nat.prod_pow_factorization_centralBinom]
    symm
    apply Finset.prod_filter_of_ne
    intro p _ h
    by_contra bad
    exact h (by simp [f, Nat.factorization_eq_zero_of_not_prime _ bad])
  have sz : (S.filter exceptional).card ≤ smallPrimes n+(doubling n).card := by
    let small := (Icc 1 (2*n).sqrt).filter Nat.Prime
    have sub : S.filter exceptional ⊆ small ∪ doubling n := by
      intro p m
      obtain ⟨pm,branch⟩ := mem_filter.mp m
      obtain ⟨pn,pp⟩ := mem_filter.mp pm
      rcases branch with low|high
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.one_lt.le,low⟩,pp⟩)
      · have lt := mem_range.mp pn
        have par := pp.eq_two_or_odd
        exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioo.mpr ⟨high,by omega⟩,pp⟩)
    exact (card_le_card sub).trans (card_union_le ..)
  rw [prod, ← Finset.prod_filter_mul_prod_filter_not S exceptional f]
  apply mul_le_mul'
  · calc
      _ ≤ ∏ _p ∈ S.filter exceptional, 2*n := by
        apply Finset.prod_le_prod'
        intro p _
        exact Nat.pow_factorization_choose_le (by omega)
      _ ≤ _ := by simpa using (pow_right_mono₀ (a:=2*n) (by omega) sz)
  · have keep : (∏ p ∈ S.filter (fun a => ¬exceptional a), f p) =
        ∏ p ∈ (S.filter (fun a => ¬exceptional a)).filter (fun p => p ≤ 2*n/3), f p := by
      symm
      apply Finset.prod_filter_of_ne
      intro p hm hf
      simp only [mem_filter,mem_range,S,exceptional,not_or] at hm
      by_contra! large
      exact hf (by simp [f,Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
        (n:=n) (p:=p) (by omega) (by omega) (by omega)])
    rw [keep]
    calc
      _ ≤ ∏ p ∈ (S.filter (fun a => ¬exceptional a)).filter (fun p => p ≤ 2*n/3), p := by
        apply Finset.prod_le_prod'
        intro p hp
        simp only [mem_filter,mem_range,S,exceptional,not_or] at hp
        apply le_trans (pow_right_mono₀ hp.1.1.2.one_lt.le ?_) (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (by omega))
      _ ≤ primorial (2*n/3) := by
        apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro p hp
          simp only [mem_filter,mem_range,S] at hp ⊢
          exact ⟨by omega,hp.1.1.2⟩
        · intro p hp _
          exact (Finset.mem_filter.mp hp).2.one_lt.le
      _ ≤ _ := primorial_le_four_pow _

/-- The elementary central-binomial-coefficient estimate for Bertrand's
postulate forces more exceptional prime factors than there are square-root
slots. At most half the slots are occupied by small primes. -/
theorem doubling_reserve (n : ℕ) (hn : 512≤n) :
    reserve n ≤ (doubling n).card := by
  by_contra! few
  have few' : smallPrimes n+(doubling n).card ≤ (2*n).sqrt := by
    change (doubling n).card < (2*n).sqrt+1-smallPrimes n at few
    omega
  have upper := (central_bound n (by omega)).trans
    (Nat.mul_le_mul_right (4^(2*n/3)) (pow_right_mono₀ (a:=2*n) (by omega) few'))
  change n.centralBinom ≤ (2*n)^(2*n).sqrt * 4^(2*n/3) at upper
  have lower := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have gap := bertrand_main_inequality hn
  have contra := Nat.mul_le_mul_left n upper
  rw [← Nat.mul_assoc] at contra
  omega

/-- Subtracting v identifies the distinct primes in (v,2v) with its smaller
eligible neighbors, without using a prime-distribution hypothesis. -/
theorem lower_reflection (v : ℕ) : (doubling v).card ≤ (lowerNeighbors v).card := by
  apply card_le_card_of_injOn (fun p => p-v)
  · intro p m
    obtain ⟨b,pr⟩ := mem_filter.mp m
    obtain ⟨lo,hi⟩ := mem_Ioo.mp b
    change p-v ∈ lowerNeighbors v
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by simpa [Nat.sub_add_cancel lo.le] using pr⟩
  · intro p pm q qm eq
    change p-v=q-v at eq
    obtain ⟨pl,_⟩ := mem_Ioo.mp (mem_filter.mp pm).1
    obtain ⟨ql,_⟩ := mem_Ioo.mp (mem_filter.mp qm).1
    omega

theorem lower_reserve (v : ℕ) (big : 512≤v) : reserve v ≤ (lowerNeighbors v).card :=
  (doubling_reserve v big).trans (lower_reflection v)

theorem lower_supply (v : ℕ) (big : 512≤v) :
    (2*v).sqrt/2 ≤ (lowerNeighbors v).card :=
  (sqrt_le_reserve v).trans (lower_reserve v big)

/-- Each eligible neighbor of the terminal tip occurs before it. Reflecting
a doubling interval about the tip gives an unconditional lower bound on how
many distinct numbers every large row visits. -/
theorem terminal_count (n : ℕ) (hn : 1024≤n) :
    ∃ k, n/2≤k ∧ k≤n ∧ (doubling k).card+1 ≤ (OMA.S_oeis_a088643.row n).toFinset.card := by
  let r := OMA.S_oeis_a088643.row n
  let t := r.getLast!
  have root : n∈r := mem_build (n:=n) (f:=n) (r:=[n]) (by simp)
  have last : t∈r := mem_last_of_ne_nil (List.ne_nil_of_mem root)
  have tn : t≤n := (build_bounds (n:=n) (f:=n) (r:=[n]) (by simp;omega) _ last).2
  let k := max (n/2) t
  have half : n/2≤k := Nat.le_max_left ..
  have tk : t≤k := Nat.le_max_right ..
  have ample : 512≤k := by omega
  have bound : (doubling k).card ≤ (r.toFinset.erase t).card := by
    apply card_le_card_of_injOn (fun p => p-t)
    · intro p m
      obtain ⟨b,pr⟩ := mem_filter.mp m
      obtain ⟨pl,ph⟩ := mem_Ioo.mp b
      have eq : p-t+t=p := Nat.sub_add_cancel (by omega)
      have ph' : p-t ≤ n := by unfold k at ph;omega
      have par := pr.eq_two_or_odd
      have diff : p-t≠t := by omega
      change p-t∈r.toFinset.erase t
      exact mem_erase.mpr ⟨diff,List.mem_toFinset.mpr (List.mem_of_mem_dropLast
        (EndpointMatching.terminal_neighbor (n:=n) (t:=t) rfl (by omega) ph' diff (by rwa [eq])))⟩
    · intro p pm q qm eq
      have pp := (mem_Ioo.mp (mem_filter.mp pm).1).1
      have qq := (mem_Ioo.mp (mem_filter.mp qm).1).1
      change p-t=q-t at eq
      omega
  have add := card_erase_add_one (List.mem_toFinset.mpr last)
  exact ⟨k,half,max_le (by omega) tn,by change _ ≤ r.toFinset.card;omega⟩

theorem row_size (n : ℕ) (hn : 1024≤n) :
    (2*(n/2)).sqrt/2+1 ≤ (OMA.S_oeis_a088643.row n).toFinset.card := by
  obtain ⟨k,half,_,cnt⟩ := terminal_count n hn
  have supply := (sqrt_le_reserve k).trans (doubling_reserve k (by omega))
  have smaller := Nat.sqrt_le_sqrt (show 2*(n/2)≤2*k by omega)
  omega

/-- For large skipped values it suffices to bound larger replacements at the
first smaller neighbor by the computable reserve. Small values retain the exact test. -/
theorem original_of_reserve_budget
    (large : ∀ n v, 512≤v → v<n → v∉beforeNeighbor n v →
      (upperSlots n v (beforeNeighbor n v)).card+1 < reserve v)
    (small : ∀ n v, 2≤v → v<512 → v<n → v∉beforeNeighbor n v →
      let s := (upperSlots n v (beforeNeighbor n v)).card
      s < (lowerNeighbors v).card ∧ ((v+1).Prime ∨
        s+1 < (freshNeighbors n v (beforeNeighbor n v)).card)) :
    type_of% @OMA.S_oeis_a088643.main := by
  apply NeighborBudget.original_of_first_neighbor_budgets
  intro n v vp vn missed
  by_cases big : 512≤v
  · have supply := lower_reserve v big
    have cap := large n v big vn missed
    have sub : lowerNeighbors v ⊆ freshNeighbors n v (beforeNeighbor n v) := by
      intro z m
      obtain ⟨b,pr⟩ := mem_filter.mp m
      obtain ⟨zp,zv⟩ := mem_Ico.mp b
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨zp,by omega⟩,NeighborBudget.before_fresh m,by omega,pr⟩
    have more := card_le_card sub
    exact ⟨by omega,Or.inr (by omega)⟩
  · exact small n v vp (by omega) vn missed

#print axioms lower_reserve
#print axioms lower_supply
#print axioms row_size
#print axioms original_of_reserve_budget
end RocheRestart.PrimeSupply
