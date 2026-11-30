import LogSupply
namespace RocheRestart.UpperTail
open OMA.S_oeis_a088643 (row)
open RocheRestart.NeighborBudget (upperSlots lowerNeighbors)
open RocheRestart.PrimeSupply (smallPrimes)

/-- A uniform lower-neighbor supply for every value in the upper half of
[1,n]. It grows on the scale n/log n. -/
def threshold (n : ℕ) := (n/3)/(Nat.log 2 (2*n)+1)-smallPrimes n

theorem upper_supply {n v : ℕ} (lo : n/2≤v) (hi : v≤n) (large : 512≤v) :
    threshold n ≤ (lowerNeighbors v).card := by
  have primeCount := (LogSupply.doubling_logarithmic v large).trans (PrimeSupply.lower_reflection v)
  have lg := Nat.log_mono_right (b:=2) (show 2*v≤2*n by omega)
  have num : n/3 ≤ 2*v-2*(2*v/3) := by omega
  have div : (n/3)/(Nat.log 2 (2*n)+1) ≤ (2*v-2*(2*v/3))/(Nat.log 2 (2*v)+1) :=
    (Nat.div_le_div_right num).trans (Nat.div_le_div_left (by omega) (by omega))
  have sub : (Finset.Icc 1 (2*v).sqrt).filter Nat.Prime ⊆
      (Finset.Icc 1 (2*n).sqrt).filter Nat.Prime := by
    intro p m
    obtain ⟨bounds,pr⟩ := Finset.mem_filter.mp m
    obtain ⟨pos,b⟩ := Finset.mem_Icc.mp bounds
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos,b.trans (Nat.sqrt_le_sqrt (by omega))⟩,pr⟩
  have few : smallPrimes v ≤ smallPrimes n := Finset.card_le_card sub
  unfold threshold
  unfold LogSupply.logarithmic at primeCount
  omega

lemma upper_capacity (n v : ℕ) (r : List ℕ) : (upperSlots n v r).card ≤ (n-v)/2 := by
  suffices card : (upperSlots n v r).card ≤ (Finset.range ((n-v)/2)).card by simpa using card
  apply Finset.card_le_card_of_injOn (fun w => (w-v)/2-1)
  · intro w m
    obtain ⟨b,_,par⟩ := Finset.mem_filter.mp m
    obtain ⟨lo,hi⟩ := Finset.mem_Ioo.mp b
    apply Finset.mem_range.mpr
    change (w-v)/2-1 < (n-v)/2
    omega
  · intro a am b bm eq
    obtain ⟨ar,_,ap⟩ := Finset.mem_filter.mp am
    obtain ⟨br,_,bp⟩ := Finset.mem_filter.mp bm
    obtain ⟨al,ah⟩ := Finset.mem_Ioo.mp ar
    obtain ⟨bl,bh⟩ := Finset.mem_Ioo.mp br
    change (a-v)/2-1=(b-v)/2-1 at eq
    omega

/-- At every start, covering a sufficiently long initial interval forces
coverage of the entire remaining upper tail. This conclusion does not assume
that the tail remained unused until the initial interval was covered. -/
theorem cover_tail {n k : ℕ} (large : 1024≤n) (half : n/2≤k+1)
    (width : (n-(k+1))/2 < threshold n)
    (low : ∀ u, 1≤u → u≤k → u∈row n) :
    (row n).toFinset=Finset.Icc 1 n := by
  ext v
  simp only [List.mem_toFinset,Finset.mem_Icc]
  constructor
  · exact build_bounds (n:=n) (r:=[n]) (f:=n) (by simp;omega) v
  · induction v using Nat.strong_induction_on with
    | h v ih =>
      rintro ⟨vp,vn⟩
      by_cases small : v≤k
      · exact low v vp small
      have demand := upper_supply (n:=n) (v:=v) (by omega) vn (by omega)
      have capacity := upper_capacity n v []
      apply NeighborBudget.covered_of_budget vp vn (fun u up uv => ih u uv ⟨up,by omega⟩)
        [] (by simp) (by simp)
      omega

/-- An endpoint in the upper half must lie sufficiently far from the start.
Every smaller neighbor of the endpoint has already spent a distinct upper
slot. The count uses no assumption on earlier coverage. -/
theorem endpoint_distance {n t : ℕ} (large : 1024≤n) (half : n/2≤t)
    (stop : (row n).getLast!=t) : 2*(threshold n-1)≤n-t := by
  have root : n∈row n := mem_build (n:=n) (f:=n) (r:=[n]) (by simp)
  have tm := mem_last_of_ne_nil (List.ne_nil_of_mem root)
  rw [stop] at tm
  have global := build_bounds (n:=n) (f:=n) (r:=[n]) (by simp;omega) t tm
  have missed := NeighborBudget.endpoint_after_neighbor (n:=n) (t:=t) (by omega) global.2 stop
  have ne : t≠n := by intro eq;rw [eq] at missed;exact missed (NeighborBudget.start_in_before n)
  have target := endpoint_neighbor_bound global.1 (by omega) stop
  have sub : lowerNeighbors t ⊆ (Finset.Icc 1 n).filter (fun w => w≠t ∧ (w+t).Prime) := by
    intro w m
    obtain ⟨b,pr⟩ := Finset.mem_filter.mp m
    obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp b
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos,by omega⟩,lt.ne,pr⟩
  have supply := (upper_supply half global.2 (by omega)).trans ((Finset.card_le_card sub).trans target)
  omega

#print axioms cover_tail
#print axioms endpoint_distance
end RocheRestart.UpperTail
