import Vacancies

namespace RocheRestart.VacancyPath
open RocheRestart.Vacancies

def Changed (x : ℕ) (s t : Finset ℕ) : Prop :=
  (x∉s ∧ t=insert x s) ∨ (x∉t ∧ s=insert x t)

def Joins (e : Edge) (x y : ℕ) := e=(x,y) ∨ e=(y,x)

/-- A discrepancy stays put until an edge incident to its current vertex
transfers it to the opposite endpoint. -/
inductive Route : List Edge → ℕ → ℕ → Prop
  | done (x) : Route [] x x
  | skip {es x y} (e : Edge) : Route es x y → Route (e::es) x y
  | move {e es x y z} : Joins e x y → Route es y z → Route (e::es) x z

private theorem update {s : Finset ℕ} {x : ℕ} (newX : x∉s) (e : Edge) (ne : e.1≠e.2) :
    Changed x (consume e s) (consume e (insert x s)) ∨
      ∃ y, Joins e x y ∧ Changed y (consume e s) (consume e (insert x s)) := by
  rcases e with ⟨a,b⟩
  change a≠b at ne
  by_cases base : a∈s ∧ b∈s
  · have both : a∈insert x s ∧ b∈insert x s :=
      ⟨Finset.mem_insert_of_mem base.1,Finset.mem_insert_of_mem base.2⟩
    have ax : a≠x := fun h => newX (h ▸ base.1)
    have bx : b≠x := fun h => newX (h ▸ base.2)
    simp only [consume,if_pos base,if_pos both]
    exact Or.inl (Or.inl ⟨by simp [newX],by simp [Finset.erase_insert_of_ne,ax.symm,bx.symm]⟩)
  by_cases both : a∈insert x s ∧ b∈insert x s
  · simp only [consume,if_neg base,if_pos both]
    rcases Finset.mem_insert.mp both.1 with rfl|am
    · have bm := (Finset.mem_insert.mp both.2).resolve_left ne.symm
      rw [Finset.erase_insert newX]
      exact Or.inr ⟨b,Or.inl rfl,Or.inr ⟨Finset.notMem_erase _ _,(Finset.insert_erase bm).symm⟩⟩
    · obtain rfl := (Finset.mem_insert.mp both.2).resolve_right (fun bm => base ⟨am,bm⟩)
      rw [Finset.erase_right_comm,Finset.erase_insert newX]
      exact Or.inr ⟨a,Or.inr rfl,Or.inr ⟨Finset.notMem_erase _ _,(Finset.insert_erase am).symm⟩⟩
  · simp only [consume,if_neg base,if_neg both]
    exact Or.inl (Or.inl ⟨newX,rfl⟩)

theorem follows {s t : Finset ℕ} {x : ℕ} (d : Changed x s t) (edges : List Edge)
    (ne : ∀ e∈edges, e.1≠e.2) :
    ∃ y, Route edges x y ∧ Changed y (scan edges s) (scan edges t) := by
  induction edges generalizing s t x with
  | nil => exact ⟨x,Route.done _,d⟩
  | cons e es ih =>
    have nextStep s t x (h : Changed x s t) :
        Changed x (consume e s) (consume e t) ∨
        ∃ y, Joins e x y ∧ Changed y (consume e s) (consume e t) := by
      rcases h with ⟨fresh,rfl⟩|⟨fresh,rfl⟩
      · exact update fresh e (ne e (by simp))
      · rcases update fresh e (ne e (by simp)) with keep|⟨y,j,swap⟩
        · exact Or.inl keep.symm
        · exact Or.inr ⟨y,j,swap.symm⟩
    have dne (e' : Edge) (m : e'∈es) := ne e' (List.mem_cons_of_mem e m)
    rcases nextStep s t x d with stay|⟨y,jump,switch⟩
    · obtain ⟨z,route,final⟩ := ih stay dne
      exact ⟨z,Route.skip e route,final⟩
    · obtain ⟨z,route,final⟩ := ih switch dne
      exact ⟨z,Route.move jump route,final⟩

def earlier (e f : Edge) := f.1<e.1 ∨ f.1=e.1 ∧ f.2<e.2

lemma order_sorted (n : ℕ) : (order n).Pairwise earlier := by
  have block (v k : ℕ) : (partners v k).Pairwise earlier := by
    induction k with
    | zero => exact .nil
    | succ k ih =>
      simp only [partners]
      split
      · apply List.pairwise_cons.mpr ⟨?_,ih⟩
        intro e m
        obtain ⟨left,_,below,_⟩ := partners_from m
        exact Or.inr ⟨left,by dsimp;omega⟩
      · exact ih
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [order,List.pairwise_append]
    refine ⟨block ..,ih,?_⟩
    intro e em f fm
    exact Or.inl (by have := (partners_from em).1;have := (order_ends n f fm).2;omega)

/-- Two successive transfers decrease the number on the same side of the
alternating path. This holds even when arbitrarily many scan edges intervene. -/
theorem two_transfers {e f : Edge} {x y z : ℕ} (ord : earlier e f)
    (up : e.2<e.1) (vp : f.2<f.1) (d : Joins e x y) (d' : Joins f y z) : z<x := by
  rcases d with rfl|rfl <;> rcases d' with rfl|rfl <;>
    simp only [earlier] at ord up vp <;> omega

/-- The last vacancy from deleting x can be reached along the sorted scan
from x itself. -/
theorem deletion_route {s : Finset ℕ} {n x : ℕ} (perfect : scan (order n) s=∅) (xm : x∈s) :
    ∃ y, Route (order n) x y ∧ scan (order n) (s.erase x)={y} := by
  have changeAt : Changed x (s.erase x) s :=
    Or.inl ⟨Finset.notMem_erase _ _,(Finset.insert_erase xm).symm⟩
  obtain ⟨y,path,endAt⟩ := follows changeAt (order n) (fun e m => (order_ends n e m).1.ne.symm)
  rw [perfect] at endAt
  rcases endAt with ⟨_,bad⟩|⟨_,eq⟩
  · have empty : y∈(∅ : Finset ℕ) := bad ▸ Finset.mem_insert_self _ _
    simp at empty
  · exact ⟨y,path,by simpa using eq⟩

#print axioms deletion_route
#print axioms two_transfers
end RocheRestart.VacancyPath
