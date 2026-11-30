import GreedyDensity

namespace RocheRestart.ParitySources
open EndpointMatching (Follows)
open GreedyDensity (sources sources_card)
open Finset

def Alternates : List ℕ → Prop
  | a::b::xs => a%2 ≠ b%2 ∧ Alternates (b::xs)
  | _ => True

lemma tail {x : ℕ} {xs : List ℕ} (alt : Alternates (x::xs)) : Alternates xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact alt.2

lemma of_walk {n x : ℕ} (pre : List ℕ) (ys : List ℕ) (xp : 1≤x)
    (walk : Follows n (pre++[x]) ys) : Alternates (x::ys) := by
  induction ys generalizing pre x with
  | nil => trivial
  | cons y ys ih =>
    obtain ⟨_,yp,newY,e⟩ := legal_next walk.1
    have ne : y≠x := fun eq => newY (by simp [eq])
    have prime : (y+x).Prime := by simpa using e
    have parity := prime.eq_two_or_odd
    exact ⟨by omega,ih (pre++[x]) yp walk.2⟩

lemma half (v : ℕ) (xs : List ℕ) (alt : Alternates xs) :
    xs.length / 2 ≤ xs.countP (fun a => decide (a%2≠v%2)) := by
  match xs with
  | [] => simp
  | [_] => simp
  | x::y::ys =>
    have prev := half v ys (tail alt.2)
    have pair : x%2 ≠ y%2 := alt.1
    simp only [List.length_cons,List.countP_cons,decide_eq_true_eq]
    split_ifs <;> omega

def lowTargets (h v : ℕ) := (Icc 1 h).filter fun y => y%2≠v%2

lemma parity {h v x : ℕ} (ys : List ℕ) (alt : Alternates (x::ys)) :
    ∀ a∈sources (lowTargets h v) x ys, a%2=v%2 := by
  induction ys generalizing x with
  | nil => simp [sources]
  | cons y ys ih =>
    intro a am
    simp only [sources] at am
    split at am
    · rename_i good
      rcases mem_insert.mp am with eq|am
      · have yn := (mem_filter.mp good).2
        have xy : x%2≠y%2 := alt.1
        omega
      · exact ih alt.2 a am
    · exact ih alt.2 a am

/-- At most n-h successors can lie above h. Alternation therefore supplies
many distinct predecessors of either prescribed parity once the prefix is long. -/
theorem size {n h x v : ℕ} (ys : List ℕ) (distinct : (x::ys).Nodup)
    (alt : Alternates (x::ys)) (bounds : ∀ a∈ys, 1≤a ∧ a≤n) :
    ys.length/2 ≤ (sources (lowTargets h v) x ys).card + (n-h) := by
  let T := ys.toFinset.filter fun a => a%2≠v%2
  have count : ys.countP (fun a => decide (a%2≠v%2)) = T.card := by
    have nd : ys.Nodup := (List.nodup_cons.mp distinct).2
    rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup (nd.filter (fun a => decide (a%2≠v%2)))]
    simp [T,List.toFinset_filter]
  have contain : T ⊆ (ys.toFinset ∩ lowTargets h v) ∪ Ioc h n := by
    intro a am
    obtain ⟨m,p⟩ := mem_filter.mp am
    have b := bounds a (List.mem_toFinset.mp m)
    by_cases ah : a≤h
    · exact mem_union_left _ (mem_inter.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨b.1,ah⟩,p⟩⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,b.2⟩)
  have first := half v ys (tail alt)
  have cap := (card_le_card contain).trans (card_union_le _ _)
  rw [count] at first
  rw [Nat.card_Ioc] at cap
  rw [sources_card _ _ _ distinct]
  exact first.trans cap

#print axioms size
end RocheRestart.ParitySources
