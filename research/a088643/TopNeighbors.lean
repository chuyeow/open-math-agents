import ParitySources
import NeighborBudget

namespace RocheRestart.TopNeighbors
open OMA.S_oeis_a088643 (row)
open GreedyDensity (sources rectangle primes)
open ParitySources (lowTargets)
open EndpointMatching (successor)
open Finset

def highNeighbors (h n v : ℕ) := (Ioc h n).filter fun b => (v+b).Prime

/-- Number of ordered common-neighbor witnesses in the upper interval. -/
def contacts (n h v : ℕ) (A : Finset ℕ) :=
  PrimeRectangles.incidences A (highNeighbors h n v) (primes n)

/-- A missing entry forces every visited neighbor to use a distinct higher
successor. -/
lemma visited_capacity {n v : ℕ} (vp : 1≤v) (vn : v<n) (miss : v∉row n)
    (B : Finset ℕ) (members : ∀ b∈B, b∈row n ∧ (b+v).Prime) :
    B.card ≤ n-1-v := by
  have process (b) (m : b∈B) := NeighborBudget.processed_of_missing
    (members b m).1 vp vn miss (members b m).2
  suffices bound : B.card ≤ (Ioo v n).card by rw [Nat.card_Ioo] at bound; omega
  apply card_le_card_of_injOn (successor n)
  · intro b bm
    obtain ⟨a,tail,path⟩ := List.nextOr_infix_of_mem_dropLast (process b bm) 0
    let z := successor n b
    have eq : row n = (a++[b])++z::tail := by simpa [z,successor,List.append_assoc] using path.symm
    have move := EndpointMatching.row_edge (a++[b]) tail (by simp) eq
    have old : v∉a++[b] := fun m => miss (eq ▸ List.mem_append_left _ m)
    obtain ⟨w,wmove,le⟩ := next_ge_candidate (n:=n) vp vn old
      (by simpa [Nat.add_comm] using (members b bm).2)
    have same := Option.some.inj (wmove.symm.trans move)
    have ne : v≠z := fun e => miss (by simp [eq,e])
    exact mem_Ioo.mpr ⟨by change v<z;omega,(legal_next move).1⟩
  · exact fun b bm c cm eq => EndpointMatching.successor_injective (process b bm) (process c cm) eq

/-- Count prime incidences by their second argument. For any fixed column
the map a ↦ a+b is injective into P. -/
lemma incidence_cap {A B P : Finset ℕ} : PrimeRectangles.incidences A B P ≤ B.card * P.card := by
  calc
    _ = ∑ b∈B, (A.filter fun a => a+b∈P).card := by
      simp only [PrimeRectangles.incidences,card_filter,sum_product]
      rw [sum_comm]
    _ ≤ ∑ _b∈B, P.card := by
      refine sum_le_sum fun b _ => ?_
      apply card_le_card_of_injOn (fun a => a+b)
      · exact fun a m => (mem_filter.mp m).2
      · exact fun a _ c _ eq => Nat.add_right_cancel eq
    _ = _ := by simp

/-- A long actual row contains enough distinct predecessors of either chosen
parity. Any common prime neighbors of those predecessors and a missing v
are already visited, and therefore spend upper slots. -/
theorem missing_contacts {n h v : ℕ} (vp : 1≤v) (vn : v<n) (miss : v∉row n) :
    ∃ A ⊆ Icc 1 n, (∀ a∈A, a%2=v%2) ∧
      ((row n).length-1)/2 ≤ A.card + (n-h) ∧ contacts n h v A ≤ (n-1-v)*(primes n).card := by
  obtain ⟨ys,eq,walk⟩ := EndpointMatching.build_follows n n [n]
  change row n=n::ys at eq
  let D := lowTargets h v
  let A := sources D n ys
  have bounds := build_bounds (n:=n) (f:=n) (r:=[n]) (by simp;omega)
  change ∀ a∈row n, 1≤a ∧ a≤n at bounds
  have alt := ParitySources.of_walk (x:=n) [] ys (by omega) walk
  have nd := eq ▸ row_nodup n
  have sub : A ⊆ Icc 1 n := by
    intro a am
    exact mem_Icc.mpr (bounds a (eq ▸ List.mem_toFinset.mp (GreedyDensity.sources_subset D n ys am)))
  refine ⟨A,sub,ParitySources.parity ys alt,?_,?_⟩
  · simpa [eq,A,D] using ParitySources.size (h:=h) (v:=v) ys nd alt
      (fun a m => bounds a (eq ▸ List.mem_cons_of_mem _ m))
  let B := (highNeighbors h n v).filter fun b => b∈row n
  have bill := visited_capacity vp vn miss B (fun b bm => by
    obtain ⟨bm,m⟩ := mem_filter.mp bm
    exact ⟨m,by simpa [Nat.add_comm] using (mem_filter.mp bm).2⟩)
  have keep : contacts n h v A = PrimeRectangles.incidences A B (primes n) := by
    unfold contacts PrimeRectangles.incidences
    congr 1
    ext x
    rcases x with ⟨a,b⟩
    simp only [B,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨am,bm⟩,p⟩
      obtain ⟨range,_⟩ := mem_filter.mp bm
      obtain ⟨high,cap⟩ := mem_Ioc.mp range
      have low : ∀ y∈D, y≤h := fun y ym => (mem_Icc.mp (mem_filter.mp ym).1).2
      have seen := rectangle D low [] n ys walk (by simp) high cap a am (mem_filter.mp p).2
      exact ⟨⟨am,bm,eq ▸ seen⟩,p⟩
    · rintro ⟨⟨am,bm,_⟩,p⟩
      exact ⟨⟨am,bm⟩,p⟩
  rw [keep]
  exact incidence_cap.trans (Nat.mul_le_mul_right _ bill)

/-- The analytic input is a bound for arbitrary dense sets of one parity,
independent of the greedy row. Every entry within q places of the top is covered. -/
theorem top_band {n h k q : ℕ} (hn : 2≤n)
    (length : k+(n-h) ≤ ((row n).length-1)/2)
    (pairs : ∀ v, 1≤v → v<n → n-v≤q → ∀ A ⊆ Icc 1 n, (∀ a∈A, a%2=v%2) →
      k≤A.card → q*(primes n).card ≤ contacts n h v A) :
    ∀ v, 1≤v → v≤n → n-v≤q → v∈row n := by
  intro v vp vn close
  by_cases same : v=n
  · subst v
    exact mem_build (n:=n) (r:=[n]) (f:=n) (x:=n) (by simp)
  by_contra missing
  obtain ⟨A,bound,par,size,cap⟩ := missing_contacts (h:=h) vp (by omega) missing
  have enough := pairs v vp (by omega) close A bound par (by omega)
  have two : 2∈primes n := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,Nat.prime_two⟩
  have pos := Finset.card_pos.mpr ⟨2,two⟩
  have slots := Nat.le_of_mul_le_mul_right (enough.trans cap) pos
  omega

#print axioms missing_contacts
#print axioms top_band
end RocheRestart.TopNeighbors
