import PrimeSupply

namespace RocheRestart.RecordBudget
open OMA.S_oeis_a088643 (row)
open RocheRestart.EndpointMatching (Follows)
open RocheRestart.NeighborBudget (lowerNeighbors upperSlots beforeNeighbor freshNeighbors)
open RocheRestart.PrimeSupply (reserve)

/-- Read up to, but excluding, the first entry strictly below the threshold. -/
def beforeSmaller (n v : ℕ) := (row n).takeWhile fun u => decide (v≤u)

lemma earlier (n v : ℕ) : beforeSmaller n v <+: beforeNeighbor n v := by
  have eq : (beforeNeighbor n v).takeWhile (fun u => decide (v≤u)) = beforeSmaller n v := by
    unfold beforeSmaller beforeNeighbor
    rw [List.takeWhile_takeWhile]
    congr 1
    funext u
    by_cases e : v≤u
    · have no : u∉lowerNeighbors v := fun m => by
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp m).1).2;omega
      simp [e,no]
    · simp [e]
  rw [←eq]
  exact List.takeWhile_prefix _

private def Alternates : List ℕ → Prop
  | a::b::xs => a%2≠b%2 ∧ Alternates (b::xs)
  | _ => True

private theorem alternates_trace (n : ℕ) (xs pre : List ℕ) (rn : pre≠[])
    (pos : 1≤pre.getLast!) (tr : Follows n pre xs) : Alternates (pre.getLast!::xs) := by
  induction xs generalizing pre with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨_,zp,fresh,edge⟩ := legal_next tr.1
    have diff : z≠pre.getLast! := fun h => fresh (h ▸ mem_last_of_ne_nil rn)
    have odd := edge.eq_two_or_odd
    exact ⟨by omega,by simpa using ih (pre++[z]) (by simp) (by simpa using zp) tr.2⟩

private lemma prefix_alt (s t : List ℕ) (alt : Alternates (s++t)) : Alternates s := by
  induction s with
  | nil => trivial
  | cons a s ih =>
    cases s with
    | nil => trivial
    | cons b s => exact ⟨alt.1,ih alt.2⟩

private theorem count_parity (s : List ℕ) (alt : Alternates s) (par : ℕ) (pb : par≤1) :
    s.length/2 ≤ (s.filter fun w => decide (w%2=par)).length := by
  match s with
  | [] => simp
  | [a] => simp
  | a::b::s =>
    have tail : Alternates s := by
      cases s with
      | nil => trivial
      | cons c cs => exact alt.2.2
    have ih := count_parity s tail par pb
    have ab := alt.1
    by_cases ea : a%2=par
    · have eb : b%2≠par := by omega
      simp [ea,eb];omega
    · have eb : b%2=par := by omega
      simp [ea,eb];omega

/-- The number of still-available higher replacements is bounded just by the
length of the portion of the row before its first smaller entry. -/
theorem record_slots {n v : ℕ} (vn : v<n) (skip : v∉beforeSmaller n v) :
    (upperSlots n v (beforeSmaller n v)).card + (beforeSmaller n v).length/2 ≤ (n-v)/2 := by
  let r := beforeSmaller n v
  let P := (r.filter fun w => decide (w%2=v%2)).toFinset
  let U := upperSlots n v r
  have pref : r <+: row n := List.takeWhile_prefix _
  have nd := (row_nodup n).sublist pref.sublist
  have bounds (u) (m : u∈r) : v<u ∧ u≤n := by
    have lo := of_decide_eq_true (List.mem_takeWhile_imp (p:=fun u => decide (v≤u)) m)
    have hi := (build_bounds (n:=n) (r:=[n]) (f:=n) (by simp;omega) u (pref.subset m)).2
    have ne : u≠v := by rintro rfl;exact skip m
    omega
  have initial := EndpointMatching.build_follows n n [n]
  obtain ⟨xs,eq,tr⟩ := initial
  have alt : Alternates (row n) := by
    change row n=n::xs at eq
    rw [eq]
    simpa using alternates_trace n xs [n] (by simp) (by simp;omega) tr
  obtain ⟨tail,rt⟩ := pref
  have counted := count_parity r (prefix_alt r tail (rt.symm ▸ alt)) (v%2) (by omega)
  have dis : Disjoint U P := by
    apply Finset.disjoint_left.mpr
    intro w m wm
    exact (Finset.mem_filter.mp m).2.1 (List.mem_filter.mp (List.mem_toFinset.mp wm)).1
  have size : (U∪P).card ≤ (Finset.range ((n-v)/2)).card := by
    apply Finset.card_le_card_of_injOn (fun w => (w-v)/2-1)
    · intro w m
      have facts : v<w ∧ w≤n ∧ w%2=v%2 := by
        rcases Finset.mem_union.mp m with u|p
        · obtain ⟨b,_,par⟩ := Finset.mem_filter.mp u
          obtain ⟨lo,hi⟩ := Finset.mem_Ioo.mp b
          exact ⟨lo,hi.le,par⟩
        · obtain ⟨wm,par⟩ := List.mem_filter.mp (List.mem_toFinset.mp p)
          exact ⟨(bounds w wm).1,(bounds w wm).2,of_decide_eq_true par⟩
      apply Finset.mem_range.mpr
      change (w-v)/2-1 < (n-v)/2
      omega
    · intro a am b bm equal
      have invariant (w) (m : w∈U∪P) : v<w ∧ w%2=v%2 := by
        rcases Finset.mem_union.mp m with u|p
        · obtain ⟨rng,_,par⟩ := Finset.mem_filter.mp u
          exact ⟨(Finset.mem_Ioo.mp rng).1,par⟩
        · obtain ⟨wm,par⟩ := List.mem_filter.mp (List.mem_toFinset.mp p)
          exact ⟨(bounds w wm).1,of_decide_eq_true par⟩
      have := invariant a am
      have := invariant b bm
      change (a-v)/2-1=(b-v)/2-1 at equal
      omega
  rw [Finset.card_union_of_disjoint dis,Finset.card_range] at size
  have pcard : P.card=(r.filter fun w => decide (w%2=v%2)).length :=
    List.toFinset_card_of_nodup (nd.filter _)
  change U.card+r.length/2 ≤ _
  omega

/-- A lower bound on the time taken to descend suffices for all large
thresholds. This condition refers only to when the greedily generated row
first gets below v. It makes no reference to prime-sum choices thereafter. -/
theorem original_of_descent_time
    (slow : ∀ n v, 512≤v → v<n → v∉beforeSmaller n v →
      (n-v)/2 + 1 < reserve v + (beforeSmaller n v).length/2)
    (small : ∀ n v, 2≤v → v<512 → v<n → v∉beforeNeighbor n v →
      let s := (upperSlots n v (beforeNeighbor n v)).card
      s < (lowerNeighbors v).card ∧ ((v+1).Prime ∨
        s+1 < (freshNeighbors n v (beforeNeighbor n v)).card)) :
    type_of% @OMA.S_oeis_a088643.main := by
  apply PrimeSupply.original_of_reserve_budget _ small
  intro n v large vn missed
  have sub := (earlier n v).subset
  have m : v∉beforeSmaller n v := fun old => missed (sub old)
  have smaller := record_slots vn m
  have time := slow n v large vn m
  have inclusion : upperSlots n v (beforeNeighbor n v) ⊆ upperSlots n v (beforeSmaller n v) := by
    intro z mem
    obtain ⟨bounds,fresh,par⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr ⟨bounds,fun old => fresh (sub old),par⟩
  have card := Finset.card_le_card inclusion
  omega

#print axioms record_slots
#print axioms original_of_descent_time
end RocheRestart.RecordBudget
