import FastRows
import FirstCut

namespace RocheRestart.SingleOutlier
open OMA.S_oeis_a088643 (row next build)
open Finset

/-- Run the greedy rule on positive, ordered labels with an arbitrary edge table. -/
def walk (edge : ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Finset ℕ → Bool
  | 0, _, s => decide (s=∅)
  | fuel+1, x, s =>
      if s=∅ then true else
      let z := FastRows.greatest (fun v => decide (v∈s) && edge x v) cap
      if z=0 then false else walk edge cap fuel z (s.erase z)

/-- An increasing relabelling preserves the greedy choice and the full continuation. -/
theorem transfer (edge : ℕ → ℕ → Bool) (cap : ℕ) (f : ℕ → ℕ) (mono : StrictMono f)
    (agree : ∀ i≤cap, ∀ j≤cap, i≠j → (edge i j=true ↔ (f j+f i).Prime))
    (n fuel : ℕ) (r : List ℕ) (x : ℕ) (s : Finset ℕ)
    (root : n∈r) (tip : r.getLast!=f x) (xc : x≤cap)
    (repr : left n r=s.image f) (bounds : ∀ v∈s, 0 < v ∧ v≤cap)
    (pass : walk edge cap fuel x s=true) : left n (build n fuel r)=∅ := by
  have empty (hf : ℕ) (none : s=∅) : left n (build n hf r)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨lp,hp,absent⟩ := mem_left.mp hv
    have old : v∈left n r := mem_left.mpr ⟨lp,hp,fun m => absent (mem_build m)⟩
    simp [repr,none] at old
  induction fuel generalizing r x s with
  | zero => exact empty _ (by simpa [walk] using pass)
  | succ fuel ih =>
    by_cases none : s=∅
    · exact empty _ none
    let ok := fun v => decide (v∈s) && edge x v
    let z := FastRows.greatest ok cap
    have gz := FastRows.greatest_spec ok cap
    change (if s=∅ then true else if z=0 then false else walk edge cap fuel z (s.erase z))=true at pass
    by_cases zero : z=0
    · simp [none,zero] at pass
    have hit : (decide (z∈s) && edge x z)=true := gz.2.1 zero
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
    have member (u : ℕ) (hu : u∈s) : f u∈left n r := repr ▸ mem_image_of_mem _ hu
    have tipmem := mem_last_of_ne_nil (List.ne_nil_of_mem root)
    have distinct (v : ℕ) (hv : v∈s) : x≠v := by
      rintro rfl
      exact (mem_left.mp (member _ hv)).2.2 (tip ▸ tipmem)
    have greater : next n r=some (f z) := by
      obtain ⟨lp,hp,absent⟩ := mem_left.mp (member z hit.1)
      apply next_of_largest lp (lt_of_le_of_ne hp (fun eq => absent (eq ▸ root))) absent
      · rw [tip];exact (agree _ xc _ gz.1 (distinct _ hit.1)).mp hit.2
      · intro v gt vn prime
        by_contra free
        have m : v∈left n r := mem_left.mpr ⟨by omega,vn.le,free⟩
        rw [repr] at m
        obtain ⟨j,jm,rfl⟩ := mem_image.mp m
        rw [tip] at prime
        have ed := (agree _ xc _ (bounds _ jm).2 (distinct _ jm)).mpr prime
        have opt : ok j=true := by simp [ok,jm,ed]
        exact (not_lt_of_ge (mono.monotone (gz.2.2 j (bounds _ jm).2 opt))) gt
    have nextRep : left n (r++[f z]) = (s.erase z).image f := by
      rw [left_step,repr]
      ext v
      simp only [mem_erase,mem_image]
      constructor
      · rintro ⟨ne,j,jm,rfl⟩
        exact ⟨j,⟨fun eq => ne (congrArg f eq),jm⟩,rfl⟩
      · rintro ⟨j,⟨ne,jm⟩,rfl⟩
        exact ⟨fun eq => ne (mono.injective eq),j,jm,rfl⟩
    simp only [if_neg none,if_neg zero] at pass
    simp only [build,greater]
    apply ih (r++[f z]) z (s.erase z) (List.mem_append_left _ root) (by simp) gz.1 nextRep
      (fun v hv => bounds v (mem_of_mem_erase hv)) pass
    intro hf se
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨lp,hp,absent⟩ := mem_left.mp hv
    have m : v∈left n (r++[f z]) := mem_left.mpr ⟨lp,hp,fun h => absent (mem_build h)⟩
    simp [nextRep,se] at m

end RocheRestart.SingleOutlier

namespace RocheRestart.SingleOutlier
open OMA.S_oeis_a088643 (row next build)
open Finset

def marks (a b c d : Bool) : ℕ → Bool
  | 1 => a
  | 3 => b
  | 5 => c
  | 7 => d
  | _ => false

def graph (mark : ℕ → Bool) (x y : ℕ) :=
  if x=8 then mark y else if y=8 then mark x else decide (y+x).Prime

theorem seven_exact (a b c d : Bool) :
    ∀ x : Fin 8, x.val∈([2,4,6] : List ℕ) →
      (walk (graph (marks a b c d)) 8 8 x.val ((Icc 1 8).erase x.val)=true ↔
        2≤[a,b,c,d].count true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem seven_check (a b c d : Bool) :
    ∀ x : Fin 8, x.val∈([2,4,6] : List ℕ) → 2≤[a,b,c,d].count true →
      walk (graph (marks a b c d)) 8 8 x.val ((Icc 1 8).erase x.val)=true :=
  fun x hx => (seven_exact a b c d x hx).mpr

/-- At the first visit to [1,7], a single remaining upper outlier of arbitrary
size is harmless if it has two distinct prime-sum neighbors among 1,3,5,7. -/
private theorem finish_seven_even (n j u x : ℕ) (hu : 7 < u) (even : u%2=0)
    (hx : x∈([2,4,6] : List ℕ)) (r : List ℕ) (hist : r=build n j [n])
    (tip : r.getLast!=x) (unused : left n r=insert u ((Icc 1 7).erase x))
    (two : 2 ≤ ([u+1,u+3,u+5,u+7].map (fun v => decide v.Prime)).count true) :
    (row n).toFinset=Icc 1 n := by
  let f (v : ℕ) := if v≤7 then v else u+(v-8)
  have order : StrictMono f := by
    intro a b ab
    dsimp [f];split_ifs <;> omega
  have xl : x≤7 := by simp at hx;omega
  let mark := marks (decide (u+1).Prime) (decide (u+3).Prime) (decide (u+5).Prime)
    (decide (u+7).Prime)
  have mark_ok (v : ℕ) (hv : v≤7) : mark v=true ↔ (u+v).Prime := by
    have no (i : ℕ) (ev : i%2=0) : ¬(u+i).Prime := by
      intro p
      have alt := p.eq_two_or_odd
      omega
    have ucomp : ¬u.Prime := by simpa using no 0 (by decide)
    interval_cases v <;> simp [mark,marks,no,ucomp]
  have agree (i : ℕ) (a : i≤8) (v : ℕ) (b : v≤8) (ne : i≠v) :
      graph mark i v=true ↔ (f v+f i).Prime := by
    by_cases ih : i=8
    · subst i
      have vsmall : v≤7 := by omega
      simpa [graph,f,vsmall,Nat.add_comm] using mark_ok v vsmall
    by_cases vh : v=8
    · subst v
      have small : i≤7 := by omega
      simpa [graph,f,ih,small] using mark_ok i small
    simp [graph,f,ih,vh,show i≤7 by omega,show v≤7 by omega]
  let s := (Icc 1 8).erase x
  have img : left n r=s.image f := by
    rw [unused]
    ext v
    simp only [mem_insert,mem_erase,mem_Icc,s,mem_image]
    constructor
    · rintro (rfl|⟨ne,lo,hi⟩)
      · exact ⟨8,⟨by omega,by omega,by omega⟩,by simp [f]⟩
      · exact ⟨v,⟨ne,lo,by omega⟩,by simp [f,hi]⟩
    · rintro ⟨i,⟨ne,lo,hi⟩,rfl⟩
      by_cases small : i≤7
      · exact Or.inr (by simp [f,small,ne,lo])
      · have eq : i=8 := by omega
        subst i
        exact Or.inl (by simp [f])
  have root : n∈r := hist ▸ mem_build (r:=[n]) (by simp)
  have result := transfer (graph mark) 8 f order agree n 8 r x s root
    (by simpa [f,xl] using tip) (by omega) img
    (fun v hv => mem_Icc.mp (mem_of_mem_erase hv))
    (seven_check _ _ _ _ ⟨x,by omega⟩ hx (by simpa using two))
  ext v
  simp only [List.mem_toFinset,mem_Icc]
  have pos : 1≤n := (mem_left.mp (unused ▸ mem_insert_self ..)).1.trans
    (mem_left.mp (unused ▸ mem_insert_self ..)).2.1
  constructor
  · exact build_bounds (n:=n) (r:=[n]) (f:=n) (by simp [pos]) v
  · intro range
    have seen : v∈build n 8 r := by
      by_contra away
      have m := (mem_left (r:=build n 8 r)).mpr ⟨range.1,range.2,away⟩
      simp [result] at m
    exact prefix_contained n (j+8) v (by simpa only [build_add,←hist] using seen)

theorem finish_seven (n j u x : ℕ) (hu : 7 < u) (small : x≤7)
    (r : List ℕ) (hist : r=build n j [n]) (tip : r.getLast!=x)
    (unused : left n r=insert u ((Icc 1 7).erase x))
    (two : 2 ≤ ([u+1,u+3,u+5,u+7].map (fun v => decide v.Prime)).count true) :
    (row n).toFinset=Icc 1 n := by
  have um : u∈left n r := unused ▸ mem_insert_self ..
  have pos : 1≤n := (mem_left.mp um).1.trans (mem_left.mp um).2.1
  have root : n∈r := hist ▸ mem_build (r:=[n]) (by simp)
  have xp : 1≤x := by
    have b := build_bounds (n:=n) (f:=j) (r:=[n]) (by simp [pos]) _
      (hist ▸ mem_last_of_ne_nil (List.ne_nil_of_mem root))
    rw [←hist,tip] at b
    exact b.1
  have balance := balanced_prefix n j pos
  change ∑ v∈left n (build n j [n]), weight v = 1-(((build n j [n]).getLast!%2 : ℕ):ℤ) at balance
  rw [←hist,tip,unused] at balance
  have fresh : u∉(Icc 1 7).erase x := fun m => (not_le_of_gt hu) (mem_Icc.mp (mem_of_mem_erase m)).2
  rw [sum_insert fresh] at balance
  have plus := Finset.add_sum_erase (Icc 1 7) weight (mem_Icc.mpr ⟨xp,small⟩)
  have low : ∑ z∈Icc 1 7,weight z=1 := by decide +kernel
  rw [low] at plus
  have both : u%2=0 ∧ x∈([2,4,6] : List ℕ) := by
    unfold weight at balance plus
    by_cases ue : u%2=0 <;> by_cases xe : x%2=0 <;>
      simp only [ue,xe,if_true,if_false] at balance plus <;> simp [ue] <;> omega
  exact finish_seven_even n j u x hu both.1 both.2 r hist tip unused two

#print axioms finish_seven
end RocheRestart.SingleOutlier
