import Mathlib.Combinatorics.Additive.Energy
import EndpointMatching

namespace RocheRestart.PrimeRectangles

open Finset
open scoped Combinatorics.Additive

/-- Count incidences between two sets of natural numbers whose sum is in P. -/
def incidences (A B P : Finset ℕ) :=
  ((A ×ˢ B).filter fun x => x.1 + x.2 ∈ P).card

private def indicator (P : Finset ℕ) (a b : ℕ) : ℕ := if a+b ∈ P then 1 else 0

private theorem square_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) s 1 f

/-- The four sums on the corners of a rectangle satisfy a single additive
equation. Keeping its first row label determines the whole rectangle. -/
theorem incidence_energy (A B P : Finset ℕ) :
    incidences A B P ^ 4 ≤ A.card ^ 3 * B.card ^ 2 * P.addEnergy P := by
  classical
  let col (b : ℕ) := ∑ a ∈ A, indicator P a b
  let common (x : ℕ × ℕ) := ∑ b ∈ B, indicator P x.1 b * indicator P x.2 b
  let R := (((A ×ˢ A) ×ˢ (B ×ˢ B)).filter fun x =>
    x.1.1+x.2.1∈P ∧ x.1.1+x.2.2∈P ∧ x.1.2+x.2.1∈P ∧ x.1.2+x.2.2∈P)
  have columns : incidences A B P = ∑ b ∈ B, col b := by
    simp only [incidences,Finset.card_filter, Finset.sum_product, col, indicator]
    rw [Finset.sum_comm]
  have overlaps : ∑ b ∈ B, (col b)^2 = ∑ x ∈ A ×ˢ A, common x := by
    simp only [col,common,sq,Finset.sum_mul,Finset.mul_sum,Finset.sum_product]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp_rw [mul_comm (indicator P _ _) (indicator P i _)]
  have corners : ∑ x ∈ A ×ˢ A, (common x)^2 = R.card := by
    simp only [R,common,sq,Finset.card_filter,Finset.sum_product,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro d _
    simp only [indicator]
    split_ifs <;> simp_all
  have rect : R.card ≤ A.card * P.addEnergy P := by
    let Q := (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun x => x.1.1+x.2.1=x.1.2+x.2.2)
    change R.card ≤ A.card * Q.card
    rw [← Finset.card_product]
    let label (x : (ℕ × ℕ) × (ℕ × ℕ)) :=
      (x.1.1, ((x.1.1+x.2.1,x.1.1+x.2.2),(x.1.2+x.2.2,x.1.2+x.2.1)))
    apply Finset.card_le_card_of_injOn label
    · rintro ⟨⟨a,c⟩,b,d⟩ mem
      change ((a,c),(b,d)) ∈ R at mem
      change label ((a,c),(b,d)) ∈ A ×ˢ Q
      simp only [R,Finset.mem_filter,Finset.mem_product] at mem
      simp only [label,Q,Finset.mem_product,Finset.mem_filter]
      exact ⟨mem.1.1.1,⟨⟨mem.2.1,mem.2.2.1⟩,mem.2.2.2.2,mem.2.2.2.1⟩,by omega⟩
    · rintro ⟨⟨a,c⟩,b,d⟩ _ ⟨⟨a',c'⟩,b',d'⟩ _ eq
      simp only [label,Prod.mk.injEq] at eq ⊢
      omega
  have first := square_sum B col
  rw [← columns,overlaps] at first
  have second := square_sum (A ×ˢ A) common
  rw [corners,Finset.card_product] at second
  calc
    incidences A B P ^ 4 = (incidences A B P ^ 2)^2 := by ring
    _ ≤ (B.card * ∑ x ∈ A ×ˢ A, common x)^2 := Nat.pow_le_pow_left first _
    _ = B.card^2 * (∑ x ∈ A ×ˢ A, common x)^2 := mul_pow ..
    _ ≤ B.card^2 * ((A.card*A.card) * (A.card * P.addEnergy P)) :=
      Nat.mul_le_mul_left _ (second.trans (Nat.mul_le_mul_left _ rect))
    _ = _ := by ring

#print axioms incidence_energy
end RocheRestart.PrimeRectangles
