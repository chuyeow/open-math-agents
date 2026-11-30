import EndpointMatching

namespace RocheRestart.NeighborBudget
open OMA.S_oeis_a088643 (row next build)
open RocheRestart.EndpointMatching (successor successor_injective successor_fresh row_edge)

def lowerNeighbors (v : ℕ) := (Finset.Ico 1 v).filter (fun u => (u+v).Prime)
def upperSlots (n v : ℕ) (seen : List ℕ) :=
  (Finset.Ioo v n).filter (fun w => w ∉ seen ∧ w % 2 = v % 2)

lemma processed_of_missing {n u v : ℕ} (up : u ∈ row n) (vp : 1 ≤ v) (vn : v < n)
    (absent : v ∉ row n) (edge : (u+v).Prime) : u ∈ (row n).dropLast := by
  have ne := List.ne_nil_of_mem up
  have eq := List.dropLast_concat_getLast ne
  have member := eq.symm ▸ up
  rcases List.mem_append.mp (show u ∈ (row n).dropLast++[(row n).getLast ne] from member) with m|tip
  · exact m
  · have last : (row n).getLast! = u := by
      simpa [List.getLast?_eq_some_getLast ne] using (List.mem_singleton.mp tip).symm
    obtain ⟨w,step,_⟩ := next_ge_candidate (n:=n) vp vn absent (by rwa [last,Nat.add_comm])
    rw [row_stopped] at step;contradiction

/-- If v is the least missed number, all its lower prime-sum neighbors must
pay for different still-available, larger successors of v's parity. The
account may start at any actual prefix that precedes those neighbors. -/
theorem least_missing {n v : ℕ} (vp : 1 ≤ v) (vn : v < n) (missing : v ∉ row n)
    (lower : ∀ u, 1 ≤ u → u < v → u ∈ row n)
    (seen : List ℕ) (pre : seen <+: row n) (untouched : ∀ u ∈ lowerNeighbors v, u ∉ seen) :
    (lowerNeighbors v).card ≤ (upperSlots n v seen).card := by
  have process {u} (m : u ∈ lowerNeighbors v) : u ∈ (row n).dropLast := by
    obtain ⟨range,pr⟩ := Finset.mem_filter.mp m
    obtain ⟨pos,ltv⟩ := Finset.mem_Ico.mp range
    exact processed_of_missing (lower _ pos ltv) vp vn missing pr
  apply Finset.card_le_card_of_injOn (successor n)
  · intro u m
    obtain ⟨range,pr⟩ := Finset.mem_filter.mp m
    obtain ⟨pos,ltv⟩ := Finset.mem_Ico.mp range
    let z := successor n u
    obtain ⟨a,b,h⟩ := List.nextOr_infix_of_mem_dropLast (process m) 0
    have eq : row n = (a++[u])++z::b := by simpa [z,successor,List.append_assoc] using h.symm
    have move := row_edge _ _ (by simp) eq
    obtain ⟨zn,zp,newZ,zEdge⟩ := legal_next move
    have tip : (a++[u]).getLast! = u := by simp
    rw [tip] at zEdge
    have old : v ∉ a++[u] := fun h => missing (eq ▸ List.mem_append_left _ h)
    obtain ⟨w,chosen,le⟩ := next_ge_candidate (n:=n) vp vn old (by rwa [tip,Nat.add_comm])
    have wz := Option.some.inj (chosen.symm.trans move)
    have nz : z ≠ v := by intro e;apply missing;rw [eq,←e];simp
    have odd₁ := pr.eq_two_or_odd
    have odd₂ := zEdge.eq_two_or_odd
    have uz : u ≠ z := fun e => newZ (by simp [←e])
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,zn⟩,
      successor_fresh pre (untouched _ m) (process m),by change z%2=v%2;omega⟩
  · intro u hu w hw eq
    exact successor_injective (process hu) (process hw) eq

/-- To extend coverage through v, it suffices to find a prefix before its
lower neighbors which has too few matching upper entries left. -/
theorem covered_of_budget {n v : ℕ} (vp : 1 ≤ v) (vn : v ≤ n)
    (lower : ∀ u, 1 ≤ u → u < v → u ∈ row n)
    (seen : List ℕ) (pre : seen <+: row n) (fresh : ∀ u ∈ lowerNeighbors v, u ∉ seen)
    (budget : (upperSlots n v seen).card < (lowerNeighbors v).card) : v ∈ row n := by
  by_cases eq : v=n
  · subst v;exact mem_build (r:=[n]) (by simp)
  by_contra absent
  exact (Nat.not_lt_of_ge (least_missing vp (by omega) absent lower seen pre fresh)) budget

/-- Every start reduces to hitting 1 and meeting the localized slot bound for
each larger number that has not already been reached. -/
theorem original_of_budgets
    (one : ∀ n, 1 ≤ n → 1 ∈ row n)
    (budget : ∀ n v, 2 ≤ v → v < n →
      ∃ seen : List ℕ, seen <+: row n ∧ (v ∈ seen ∨
        ((∀ u ∈ lowerNeighbors v, u ∉ seen) ∧
          (upperSlots n v seen).card < (lowerNeighbors v).card))) :
    type_of% @OMA.S_oeis_a088643.main := by
  intro n pos
  ext v
  simp only [List.mem_toFinset,Finset.mem_Icc]
  constructor
  · exact build_bounds (n:=n) (r:=[n]) (f:=n) (by simp [pos]) v
  · induction v using Nat.strong_induction_on with
    | h v ih =>
      rintro ⟨vp,vn⟩
      by_cases eq : v=n
      · subst v;exact mem_build (r:=[n]) (by simp)
      by_cases v1 : v=1
      · exact v1 ▸ one n pos
      obtain ⟨seen,pre,old|⟨fresh,small⟩⟩ := budget n v (by omega) (by omega)
      · exact pre.subset old
      · exact covered_of_budget vp vn (fun u up uv => ih u uv ⟨up,by omega⟩) seen pre fresh small

#print axioms original_of_budgets
end RocheRestart.NeighborBudget

namespace RocheRestart.NeighborBudget
open OMA.S_oeis_a088643 (row)
open RocheRestart.EndpointMatching

/-- Stop just before the first lower prime-sum neighbor of v. -/
def beforeNeighbor (n v : ℕ) := (row n).takeWhile fun u => decide (u ∉ lowerNeighbors v)

lemma before_prefix (n v : ℕ) : beforeNeighbor n v <+: row n :=
  List.takeWhile_prefix _

lemma before_fresh {n v u : ℕ} (hu : u ∈ lowerNeighbors v) : u ∉ beforeNeighbor n v := by
  intro bad
  have ok := List.mem_takeWhile_imp (p := fun w => decide (w ∉ lowerNeighbors v)) bad
  exact (of_decide_eq_true ok) hu

lemma has_lower {v : ℕ} (hv : 2 ≤ v) : (lowerNeighbors v).Nonempty := by
  obtain ⟨p,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul v (by omega)
  have odd := prime.eq_two_or_odd
  refine ⟨p-v,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩⟩
  simpa [Nat.sub_add_cancel lo.le] using prime

/-- An endpoint above 1 occurs after at least one of its lower neighbors. -/
theorem endpoint_after_neighbor {n t : ℕ} (ht : 2 ≤ t) (tn : t ≤ n)
    (ending : (row n).getLast! = t) : t ∉ beforeNeighbor n t := by
  intro early
  obtain ⟨u,hu⟩ := has_lower ht
  obtain ⟨range,edge⟩ := Finset.mem_filter.mp hu
  obtain ⟨up,ut⟩ := Finset.mem_Ico.mp range
  have processed := terminal_neighbor ending up (by omega) (by omega) edge
  obtain ⟨tail,eq⟩ := before_prefix n t
  cases tail with
  | nil =>
    have full : beforeNeighbor n t = row n := by simpa using eq
    exact before_fresh hu (full ▸ List.mem_of_mem_dropLast processed)
  | cons z zs => exact endpoint_fresh _ _ eq.symm ending early

/-- Every unused neighbor of a proposed endpoint must later take a different
successor at least as large as that endpoint. -/
def freshNeighbors (n t : ℕ) (seen : List ℕ) :=
  (Finset.Icc 1 n).filter fun u => u ∉ seen ∧ u ≠ t ∧ (u+t).Prime

theorem terminal_budget {n t : ℕ} (ht : 1 ≤ t) (tn : t < n)
    (ending : (row n).getLast! = t) (seen : List ℕ) (pre : seen <+: row n) :
    (freshNeighbors n t seen).card ≤ (upperSlots n t seen).card+1 := by
  have process {u} (m : u ∈ freshNeighbors n t seen) : u ∈ (row n).dropLast := by
    obtain ⟨range,_,ne,pr⟩ := Finset.mem_filter.mp m
    obtain ⟨pos,hi⟩ := Finset.mem_Icc.mp range
    exact terminal_neighbor ending pos hi ne pr
  calc
    _ ≤ (insert t (upperSlots n t seen)).card := by
      apply Finset.card_le_card_of_injOn (successor n)
      · intro u m
        obtain ⟨range,fresh,ne,pr⟩ := Finset.mem_filter.mp m
        obtain ⟨pos,_⟩ := Finset.mem_Icc.mp range
        obtain ⟨_,zn,ze,_,rank,_⟩ := successor_constraints ht tn ending (process m)
        have ge := rank pr
        by_cases eq : successor n u = t
        · simp [eq]
        · apply Finset.mem_insert_of_mem
          have odd₁ := pr.eq_two_or_odd
          have odd₂ := ze.eq_two_or_odd
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,zn⟩,
            successor_fresh pre fresh (process m),by omega⟩
      · intro u hu w hw eq
        exact successor_injective (process hu) (process hw) eq
    _ ≤ _ := Finset.card_insert_le _ _

lemma start_in_before (n : ℕ) : n ∈ beforeNeighbor n n := by
  obtain ⟨zs,eq,_⟩ := build_follows n n [n]
  change row n = n::zs at eq
  have notLower : n ∉ lowerNeighbors n := by simp [lowerNeighbors]
  simp [beforeNeighbor,eq,notLower]

/-- A single condition at a specified prefix for each skipped number suffices.
The extra slot can be allowed if the proposed endpoint would itself force
a visit to 1. -/
theorem original_of_first_neighbor_budgets
    (budget : ∀ n v, 2 ≤ v → v < n → v ∉ beforeNeighbor n v →
      let d := (lowerNeighbors v).card
      let s := (upperSlots n v (beforeNeighbor n v)).card
      s < d ∧ ((v+1).Prime ∨ s+1 < (freshNeighbors n v (beforeNeighbor n v)).card)) :
    type_of% @OMA.S_oeis_a088643.main := by
  apply original_of_budgets
  · intro n pos
    let t := (row n).getLast!
    have root : n ∈ row n := mem_build (r:=[n]) (by simp)
    have member : t ∈ row n := mem_last_of_ne_nil (List.ne_nil_of_mem root)
    obtain ⟨tp,tn⟩ := build_bounds (n:=n) (r:=[n]) (f:=n) (by simp [pos]) t member
    by_cases one : t=1
    · exact one ▸ member
    have late := endpoint_after_neighbor (n:=n) (t:=t) (by omega) tn rfl
    have ne : t ≠ n := by intro e;exact late (e.symm ▸ start_in_before n)
    obtain ⟨_,edge|strong⟩ := budget n t (by omega) (by omega) late
    · exact List.mem_of_mem_dropLast (terminal_neighbor (t:=t) rfl (v:=1) (by decide) pos
        (by omega) (by rwa [Nat.add_comm]))
    · exact (Nat.not_lt_of_ge (terminal_budget tp (by omega) rfl _ (before_prefix n t))) strong |>.elim
  · intro n v hv vn
    refine ⟨beforeNeighbor n v,before_prefix n v,?_⟩
    by_cases e : v ∈ beforeNeighbor n v
    · exact Or.inl e
    · exact Or.inr ⟨fun _ h => before_fresh h,(budget n v hv vn e).1⟩

#print axioms original_of_first_neighbor_budgets
end RocheRestart.NeighborBudget
