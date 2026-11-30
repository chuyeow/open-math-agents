import RecordBudget
namespace RocheRestart.LogSupply
open RocheRestart.PrimeSupply (doubling smallPrimes reserve)
open RocheRestart.NeighborBudget (lowerNeighbors beforeNeighbor upperSlots freshNeighbors)
open RocheRestart.RecordBudget (beforeSmaller)

/-- A dyadic version of the central-binomial prime count. The first term
grows on the scale n/log n, and only the primes up to sqrt(2n) are deducted. -/
def logarithmic (n : ℕ) :=
  (2*n-2*(2*n/3))/(Nat.log 2 (2*n)+1) - smallPrimes n

theorem doubling_logarithmic (n : ℕ) (big : 512≤n) :
    logarithmic n ≤ (doubling n).card := by
  let k := Nat.log 2 (2*n)+1
  let d := smallPrimes n+(doubling n).card
  have loose : 2*n ≤ 2^k := (Nat.lt_pow_succ_log_self (b:=2) (by decide) (2*n)).le
  have lower := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have bin := PrimeSupply.central_bound n (by omega)
  change n.centralBinom ≤ (2*n)^d * 4^(2*n/3) at bin
  have bigger : 4^n < 2^k * ((2^k)^d * 4^(2*n/3)) := by
    apply lower.trans_le
    apply Nat.mul_le_mul (show n≤2^k by omega)
    exact bin.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left loose d))
  have four (r : ℕ) : (4:ℕ)^r=2^(2*r) := by rw [pow_mul];rfl
  simp only [four,←pow_mul,←pow_add] at bigger
  have exp : 2*n < k+(k*d+2*(2*n/3)) :=
    (pow_lt_pow_iff_right₀ (a:=2) (by decide)).mp bigger
  have div : (2*n-2*(2*n/3))/k < d+1 := by
    apply (Nat.div_lt_iff_lt_mul (by dsimp [k];omega)).mpr
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm d k]
    omega
  unfold logarithmic
  change (2*n-2*(2*n/3))/k - smallPrimes n ≤ (doubling n).card
  dsimp [d] at div
  omega

/-- A uniform lower bound for the size of every row. Its leading term is
proportional to n/log n. The correction counts primes only up to sqrt(2n). -/
theorem row_size (n : ℕ) (large : 1024≤n) :
    (n/3)/(Nat.log 2 (2*n)+1) - smallPrimes n + 1 ≤
      (OMA.S_oeis_a088643.row n).toFinset.card := by
  obtain ⟨k,kl,ku,cap⟩ := PrimeSupply.terminal_count n large
  have supply := doubling_logarithmic k (by omega)
  have logle := Nat.log_mono_right (b:=2) (show 2*k≤2*n by omega)
  have num : n/3 ≤ 2*k-2*(2*k/3) := by omega
  have div : (n/3)/(Nat.log 2 (2*n)+1) ≤ (2*k-2*(2*k/3))/(Nat.log 2 (2*k)+1) :=
    (Nat.div_le_div_right num).trans (Nat.div_le_div_left (by omega) (by omega))
  have sub : (Finset.Icc 1 (2*k).sqrt).filter Nat.Prime ⊆
      (Finset.Icc 1 (2*n).sqrt).filter Nat.Prime := by
    intro p m
    obtain ⟨bounds,pr⟩ := Finset.mem_filter.mp m
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp bounds
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi.trans (Nat.sqrt_le_sqrt (by omega))⟩,pr⟩
  have few : smallPrimes k ≤ smallPrimes n := Finset.card_le_card sub
  unfold logarithmic at supply
  omega

def supply (v : ℕ) := max (reserve v) (logarithmic v)

theorem enough (v : ℕ) (big : 512≤v) : supply v ≤ (lowerNeighbors v).card := by
  exact max_le (PrimeSupply.lower_reserve v big)
    ((doubling_logarithmic v big).trans (PrimeSupply.lower_reflection v))

/-- Using the logarithmic supply weakens the required descent-time bound at
large v while retaining the small finite-root estimate where it is better. -/
theorem original_of_descent_time
    (slow : ∀ n v, 512≤v → v<n → v∉beforeSmaller n v →
      (n-v)/2+1 < supply v+(beforeSmaller n v).length/2)
    (small : ∀ n v, 2≤v → v<512 → v<n → v∉beforeNeighbor n v →
      let s := (upperSlots n v (beforeNeighbor n v)).card
      s < (lowerNeighbors v).card ∧ ((v+1).Prime ∨
        s+1 < (freshNeighbors n v (beforeNeighbor n v)).card)) :
    type_of% @OMA.S_oeis_a088643.main := by
  apply NeighborBudget.original_of_first_neighbor_budgets
  intro n v vp vn missed
  by_cases big : 512≤v
  · have sub := (RecordBudget.earlier n v).subset
    have m : v∉beforeSmaller n v := fun old => missed (sub old)
    have slots := RecordBudget.record_slots vn m
    have time := slow n v big vn m
    have cap := enough v big
    have incline : upperSlots n v (beforeNeighbor n v) ⊆ upperSlots n v (beforeSmaller n v) := by
      intro z mem
      obtain ⟨bounds,fresh,par⟩ := Finset.mem_filter.mp mem
      exact Finset.mem_filter.mpr ⟨bounds,fun old => fresh (sub old),par⟩
    have cnt := Finset.card_le_card incline
    have includeLower : lowerNeighbors v ⊆ freshNeighbors n v (beforeNeighbor n v) := by
      intro z mem
      obtain ⟨b,pr⟩ := Finset.mem_filter.mp mem
      obtain ⟨zp,zv⟩ := Finset.mem_Ico.mp b
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨zp,by omega⟩,
        NeighborBudget.before_fresh mem,by omega,pr⟩
    have fresh := Finset.card_le_card includeLower
    exact ⟨by omega,Or.inr (by omega)⟩
  · exact small n v vp (by omega) vn missed

#print axioms doubling_logarithmic
#print axioms row_size
#print axioms original_of_descent_time
end RocheRestart.LogSupply
