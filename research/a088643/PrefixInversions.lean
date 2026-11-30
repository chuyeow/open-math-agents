import HeightEnergy

namespace RocheRestart.PrefixInversions
open Finset

def inversions (n : ℕ) (s : Finset ℕ) := ∑ z∈s, (Ioc z n \ s).card

private def internal (s : Finset ℕ) := ∑ z∈s, (s.filter (z<·)).card

private lemma internal_count (s : Finset ℕ) : 2*internal s + s.card = s.card^2 := by
  induction s using Finset.induction_on_max with
  | empty => simp [internal]
  | insert a s high ih =>
    have fresh : a∉s := fun m => (Nat.lt_irrefl a) (high a m)
    have inside : internal (insert a s)=internal s+s.card := by
      rw [internal,sum_insert fresh]
      have first : ((insert a s).filter (a<·)).card=0 := by
        simp only [card_eq_zero,filter_eq_empty_iff,mem_insert]
        rintro b (rfl|bm)
        · omega
        · exact (high b bm).asymm
      rw [first,zero_add]
      calc
        _ = ∑ z∈s, ((s.filter (z<·)).card+1) := by
          apply sum_congr rfl
          intro z zm
          rw [filter_insert,if_pos (high z zm),card_insert_of_notMem (fun m => fresh (mem_filter.mp m).1)]
        _ = _ := by simp [internal,sum_add_distrib]
    rw [inside,card_insert_of_notMem fresh]
    nlinarith

theorem height_identity {n : ℕ} (s : Finset ℕ) (bound : ∀ z∈s, z≤n) :
    2*(∑ z∈s, (n-z)) + s.card = s.card^2 + 2*inversions n s := by
  have split : (∑ z∈s, (n-z)) = internal s + inversions n s := by
    rw [internal,inversions,←sum_add_distrib]
    apply sum_congr rfl
    intro z zm
    have eq : Ioc z n ∩ s = s.filter (z<·) := by
      ext y
      simp only [mem_inter,mem_Ioc,mem_filter]
      exact ⟨fun m => ⟨m.2,m.1.1⟩,fun m => ⟨⟨m.2,bound _ m.1⟩,m.1⟩⟩
    have := card_sdiff_add_card_inter (Ioc z n) s
    rw [eq,Nat.card_Ioc] at this
    omega
  have := internal_count s
  omega

/-- A block of low visits and a disjoint block of higher holes create one
inversion per cross pair. -/
theorem cross {n : ℕ} (s low high : Finset ℕ) (sub : low ⊆ s)
    (above : ∀ l∈low, ∀ u∈high, l<u ∧ u≤n ∧ u∉s) :
    low.card*high.card ≤ inversions n s := by
  calc
    _ = ∑ _l∈low, high.card := by simp
    _ ≤ ∑ l∈low, (Ioc l n \ s).card := by
      apply sum_le_sum
      intro l lm
      apply card_le_card
      intro u um
      obtain ⟨lu,un,absent⟩ := above l lm u um
      exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨lu,un⟩,absent⟩
    _ ≤ _ := sum_le_sum_of_subset sub

/-- In one residue class the ranks n-z must be at least W apart. -/
theorem residue_cost {W : ℕ} (s : Finset ℕ) (wp : 0<W)
    (same : ∀ a∈s, ∀ b∈s, a%W=b%W) (n : ℕ) (bound : ∀ z∈s, z≤n) :
    W*s.card^2 ≤ 2*(∑ z∈s, (n-z)) + W*s.card := by
  induction s using Finset.induction_on_max generalizing n with
  | empty => simp
  | insert a s high ih =>
    have fresh : a∉s := fun m => (Nat.lt_irrefl a) (high a m)
    have an := bound _ (mem_insert_self ..)
    have sep (b) (bm : b∈s) : b+W≤a := by
      have lt := high b bm
      have eq := same a (mem_insert_self ..) b (mem_insert_of_mem bm)
      have ad := Nat.mod_add_div a W
      have bd := Nat.mod_add_div b W
      have quot : b/W < a/W := by
        by_contra! ge
        have := Nat.mul_le_mul_left W ge
        omega
      have ge := Nat.mul_le_mul_left W (Nat.succ_le_of_lt quot)
      rw [Nat.mul_succ] at ge
      omega
    have past := ih (fun b bm c cm => same b (mem_insert_of_mem bm) c (mem_insert_of_mem cm)) (n-W)
      (fun b bm => by have := sep b bm;omega)
    have lift : ∑ z∈s, (n-z) = (∑ z∈s, (n-W-z)) + s.card*W := by
      calc
        _ = ∑ z∈s, ((n-W-z)+W) := sum_congr rfl (fun z zm => by have := sep z zm;omega)
        _ = _ := by simp [sum_add_distrib]
    rw [sum_insert fresh,card_insert_of_notMem fresh,lift]
    nlinarith

#print axioms height_identity
#print axioms residue_cost
end RocheRestart.PrefixInversions
