import HeightEnergy
import PrefixInversions

namespace RocheRestart.LocalCharges
open Finset
open EndpointMatching (Follows)
open HeightEnergy (potential potential_insert)

/-- At a move from a to z the priority rule pays for the higher ambient
vertices. Earlier vertices at or below z give additional disjoint charges. -/
noncomputable def bill (w : ℕ → ℝ) (U seen : Finset ℕ) (a z : ℕ) : ℝ :=
  (∑ b∈U.filter (z<·), w (a+b)) + ∑ b∈seen.filter (·≤z), w (a+b)

theorem bill_le {n a z : ℕ} (old pre : List ℕ) (U : Finset ℕ)
    (dom : ∀ b∈U, 1≤b ∧ b≤n ∧ b∉old)
    (root : n∈old++(pre++[a]))
    (move : OMA.S_oeis_a088643.next n (old++(pre++[a])) = some z)
    (w : ℕ → ℝ) (pos : ∀ p, 0≤w p) (supp : ∀ p, 0<w p → p.Prime) :
    bill w U (insert a pre.toFinset) a z ≤ ∑ b∈insert a pre.toFinset, w (a+b) := by
  classical
  let S := insert a pre.toFinset
  let A := U.filter (z<·)
  let B := A.filter (fun b => w (a+b) ≠ 0)
  have sumB : ∑ b∈B, w (a+b) = ∑ b∈A, w (a+b) := by
    apply sum_subset (filter_subset ..)
    intro b bm missing
    by_contra nz
    exact missing (mem_filter.mpr ⟨bm,nz⟩)
  have sub : B ⊆ S.filter (z<·) := by
    intro b bm
    obtain ⟨am,nz⟩ := mem_filter.mp bm
    obtain ⟨um,zb⟩ := mem_filter.mp am
    obtain ⟨bp,bn,notOld⟩ := dom b um
    refine mem_filter.mpr ⟨?_,zb⟩
    by_contra outside
    have absent : b∉old++(pre++[a]) := by
      simpa only [List.mem_append,List.mem_singleton,not_or] using
        (show b∉old ∧ b∉pre ∧ b≠a from ⟨notOld,fun m => outside (mem_insert_of_mem (List.mem_toFinset.mpr m)),
          fun eq => outside (eq ▸ mem_insert_self ..)⟩)
    have lt : b<n := lt_of_le_of_ne bn (fun e => absent (e ▸ root))
    have prime := supp _ (lt_of_le_of_ne (pos _) (Ne.symm nz))
    have tip : (old++(pre++[a])).getLast! = a := by simp [← List.append_assoc]
    obtain ⟨u,decision,le⟩ := next_ge_candidate (r:=old++(pre++[a])) bp lt absent
      (by rwa [tip,Nat.add_comm])
    have eq := Option.some.inj (decision.symm.trans move)
    omega
  have first : ∑ b∈A, w (a+b) ≤ ∑ b∈S.filter (z<·), w (a+b) := by
    rw [←sumB]
    apply sum_le_sum_of_subset_of_nonneg sub
    exact fun _ _ _ => pos _
  have split : (∑ b∈S.filter (z<·), w (a+b)) + (∑ b∈S.filter (·≤z), w (a+b)) =
      ∑ b∈S, w (a+b) := by
    simpa only [not_lt] using sum_filter_add_sum_filter_not S (fun b => z<b) (fun b => w (a+b))
  exact (add_le_add_left first _).trans_eq split

noncomputable def bills (w : ℕ → ℝ) (U : Finset ℕ) :
    Finset ℕ → ℕ → List ℕ → ℝ
  | _, _, [] => 0
  | prev, a, z::zs => bill w U (insert a prev) a z + bills w U (insert a prev) z zs

/-- Earlier history is excluded from the edge budget. U may consist of a
fresh lower interval together with the high vertices selected later. -/
theorem segment_budget {n x : ℕ} (old pre ys : List ℕ) (U : Finset ℕ)
    (dom : ∀ b∈U, 1≤b ∧ b≤n ∧ b∉old)
    (root : n∈old++(pre++[x])) (walk : Follows n (old++(pre++[x])) ys)
    (distinct : (pre++x::ys).Nodup)
    (w : ℕ → ℝ) (pos : ∀ p, 0≤w p) (supp : ∀ p, 0<w p → p.Prime) :
    2*bills w U pre.toFinset x ys + potential w pre.toFinset ≤
      potential w (pre++x::ys).toFinset := by
  induction ys generalizing pre x with
  | nil =>
    have fresh : x∉pre := fun m => (List.nodup_append.mp distinct).2.2 x m x (by simp) rfl
    have eq : (pre++[x]).toFinset = insert x pre.toFinset := by simp
    simp only [bills,mul_zero,zero_add,eq,potential_insert w _ _ (by simpa using fresh : x∉pre.toFinset)]
    have := sum_nonneg (s:=insert x pre.toFinset) (fun b _ => pos (x+b))
    linarith
  | cons z zs ih =>
    let r := pre++[x]
    have root' : n∈old++(r++[z]) := by
      simpa [r,List.append_assoc] using List.mem_append_left [z] root
    have later := ih r root' (by simpa [r,List.append_assoc] using walk.2)
      (by simpa [r,List.append_assoc] using distinct)
    have now := bill_le old pre U dom root walk.1 w pos supp
    have fresh : x∉pre := fun m => (List.nodup_append.mp distinct).2.2 x m x (by simp) rfl
    have eq : r.toFinset = insert x pre.toFinset := by simp [r]
    rw [eq,potential_insert w _ _ (by simpa using fresh)] at later
    simp only [r,List.append_assoc,List.singleton_append] at later
    simp only [bills]
    linarith

#print axioms segment_budget
end RocheRestart.LocalCharges

namespace RocheRestart.LocalCharges
open Finset

def edgeWeight (w : ℕ → ℝ) (A B : Finset ℕ) : ℝ := ∑ a∈A, ∑ b∈B, w (a+b)

lemma edge_comm (w : ℕ → ℝ) (A B : Finset ℕ) : edgeWeight w A B = edgeWeight w B A := by
  unfold edgeWeight
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl (fun a _ => by rw [Nat.add_comm])

lemma edge_union (w : ℕ → ℝ) (A B C : Finset ℕ) (dis : Disjoint A B) :
    edgeWeight w (A∪B) C = edgeWeight w A C + edgeWeight w B C := sum_union dis

lemma edge_bound (w : ℕ → ℝ) (A B : Finset ℕ) (m : ℝ)
    (bound : ∀ a∈A, ∀ b∈B, w (a+b) ≤ m) :
    edgeWeight w A B ≤ (A.card:ℝ)*B.card*m := by
  calc
    _ ≤ ∑ _a∈A, ∑ _b∈B, m :=
      sum_le_sum (fun a am => sum_le_sum (fun b bm => bound a am b bm))
    _ = _ := by simp [mul_assoc]

/-- The entire cross term cancels, except for sources that selected a high
entry or had yet to leave. The conclusion allows high sources in both groups. -/
theorem cancel_high (w : ℕ → ℝ) (L F lowSrc other : Finset ℕ)
    (dLF : Disjoint L F) (dSrc : Disjoint lowSrc other)
    (same : L∪F=lowSrc∪other) (pos : ∀ p, 0 ≤ w p) (m : ℝ)
    (bound : ∀ a∈other, ∀ b∈F, w (a+b) ≤ m) :
    edgeWeight w (L∪F) (L∪F) - 2*edgeWeight w lowSrc F ≤
      edgeWeight w L L + 2*other.card*F.card*m := by
  have src := edge_union w lowSrc other F dSrc
  rw [←same,edge_union w L F F dLF] at src
  have low : edgeWeight w L (L∪F) = edgeWeight w L L + edgeWeight w L F := by
    rw [edge_comm w L (L∪F),edge_union w L F L dLF,edge_comm w F L]
  have high : edgeWeight w F (L∪F) = edgeWeight w L F + edgeWeight w F F := by
    rw [edge_comm w F (L∪F),edge_union w L F F dLF]
  rw [edge_union w L F (L∪F) dLF,low,high]
  have nn : 0 ≤ edgeWeight w F F := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => pos _))
  have upper := edge_bound w other F m bound
  linarith only [src,nn,upper,show 2*(other.card:ℝ)*F.card*m = 2*((other.card:ℝ)*F.card*m) by ring]

#print axioms cancel_high
end RocheRestart.LocalCharges
