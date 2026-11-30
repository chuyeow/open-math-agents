import PrimeRectangles

namespace RocheRestart.GreedyDensity
open OMA.S_oeis_a088643 (build row)
open EndpointMatching (Follows)
open PrimeRectangles (incidences incidence_energy)
open Finset

/-- Predecessors of entries selected from D. The starting vertex has no predecessor. -/
def sources (D : Finset ℕ) (x : ℕ) : List ℕ → Finset ℕ
  | [] => ∅
  | y::ys => if y∈D then insert x (sources D y ys) else sources D y ys

lemma sources_subset (D : Finset ℕ) (x : ℕ) (ys : List ℕ) :
    sources D x ys ⊆ (x::ys).toFinset := by
  induction ys generalizing x with
  | nil => simp [sources]
  | cons y ys ih =>
    intro a ha
    simp only [sources] at ha
    by_cases h : y∈D
    · rw [if_pos h] at ha
      rcases mem_insert.mp ha with rfl|ha
      · simp
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (ih y ha)))
    · rw [if_neg h] at ha
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (ih y ha)))

theorem sources_card (D : Finset ℕ) (x : ℕ) (ys : List ℕ) (distinct : (x::ys).Nodup) :
    (sources D x ys).card = (ys.toFinset ∩ D).card := by
  induction ys generalizing x with
  | nil => simp [sources]
  | cons y ys ih =>
    obtain ⟨xn,tail⟩ := List.nodup_cons.mp distinct
    have yn := (List.nodup_cons.mp tail).1
    have fresh : x∉sources D y ys := fun m => xn (List.mem_toFinset.mp (sources_subset _ _ _ m))
    by_cases mem : y∈D
    · rw [sources,if_pos mem,card_insert_of_notMem fresh,ih y tail,List.toFinset_cons,
        insert_inter_of_mem mem,card_insert_of_notMem]
      simp [yn]
    · rw [sources,if_neg mem,ih y tail,List.toFinset_cons,insert_inter_of_notMem mem]

/-- The neighbors above every selected successor have already been visited
in the same prefix. This statement applies before the row reaches its endpoint. -/
theorem rectangle {n h b : ℕ} (D : Finset ℕ) (low : ∀ y∈D, y≤h)
    (pre : List ℕ) (x : ℕ) (ys : List ℕ) (walk : Follows n (pre++[x]) ys)
    (root : n∈pre++[x]) (above : h<b) (cap : b≤n) :
    ∀ a∈sources D x ys, (a+b).Prime → b∈pre++x::ys := by
  induction ys generalizing pre x with
  | nil => simp [sources]
  | cons y ys ih =>
    intro a ha prime
    have step := walk.1
    have rest := walk.2
    have oldroot : n∈(pre++[x])++[y] := List.mem_append_left _ root
    have later (m : a∈sources D y ys) : b∈pre++x::y::ys := by
      simpa [List.append_assoc] using ih (pre++[x]) y rest oldroot a m prime
    simp only [sources] at ha
    split at ha
    · rename_i mem
      rcases mem_insert.mp ha with eq|after
      · subst a
        by_contra absent
        have fresh : b∉pre++[x] := fun m => absent (by
          simpa [List.append_assoc] using List.mem_append_left (y::ys) m)
        have diff : b≠n := fun e => fresh (e ▸ root)
        obtain ⟨v,choice,big⟩ := next_ge_candidate (n:=n) (u:=b) (by omega) (by omega)
          fresh (by simpa [Nat.add_comm] using prime)
        have eq := Option.some.inj (choice.symm.trans step)
        have := low y mem
        omega
      · exact later after
    · exact later ha

def visited (l h : ℕ) (r : List ℕ) : Finset ℕ := r.toFinset ∩ Ioc l h
def primes (n : ℕ) : Finset ℕ := (Icc 1 (2*n)).filter Nat.Prime

/-- Finite fourth-moment bound for any actual prefix. Each predecessor in A
supplies at least d prime sums from the upper interval. -/
theorem prefix_bound {n l h H d : ℕ} (lh : l≤h) (hn : h<n) (cap : H≤n)
    (ys : List ℕ) (walk : Follows n [n] ys) (distinct : (n::ys).Nodup)
    (bounds : ∀ a∈n::ys, a≤n)
    (supply : ∀ a≤n, d ≤ ((Ioc h H).filter fun b => (a+b).Prime).card) :
    (visited l h (n::ys)).card * d^4 ≤
      (visited l H (n::ys)).card^2 * (primes n).addEnergy (primes n) := by
  let D := Ioc l h
  let A := sources D n ys
  let B := visited l H (n::ys)
  have size : A.card = (visited l h (n::ys)).card := by
    rw [sources_card _ _ _ distinct]
    simp [visited,D,insert_inter_of_notMem,show n∉Ioc l h by simp;omega]
  have nbr (a) (am : a∈A) :
      (Ioc h H).filter (fun b => (a+b).Prime) ⊆ B.filter (fun b => a+b∈primes n) := by
    intro b bm
    obtain ⟨range,pr⟩ := mem_filter.mp bm
    obtain ⟨hb,bH⟩ := mem_Ioc.mp range
    have here := rectangle D (fun _ m => (mem_Ioc.mp m).2) [] n ys walk (by simp) hb
      (bH.trans cap) a am pr
    have an := bounds a (List.mem_toFinset.mp (sources_subset _ _ _ am))
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨List.mem_toFinset.mpr here,mem_Ioc.mpr ⟨by omega,bH⟩⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,pr⟩⟩
  have count : A.card*d ≤ incidences A B (primes n) := by
    calc
      A.card*d = ∑ _a ∈ A, d := by simp
      _ ≤ ∑ a ∈ A, (B.filter fun b => a+b∈primes n).card := by
        apply sum_le_sum
        intro a am
        exact (supply _ (bounds a (List.mem_toFinset.mp (sources_subset _ _ _ am)))).trans
          (card_le_card (nbr a am))
      _ = _ := by simp only [incidences,card_filter,sum_product]
  have energy := incidence_energy A B (primes n)
  rw [← size]
  change A.card*d^4 ≤ B.card^2 * _
  rcases Nat.eq_zero_or_pos A.card with zero | pos
  · simp [zero]
  · have le := (Nat.pow_le_pow_left count 4).trans energy
    rw [mul_pow] at le
    apply Nat.le_of_mul_le_mul_left (show A.card^3 * _ ≤ A.card^3 * _ from ?_) (by positivity)
    calc
      A.card^3*(A.card*d^4) = A.card^4*d^4 := by ring
      _ ≤ _ := le
      _ = _ := by ring

#print axioms prefix_bound
end RocheRestart.GreedyDensity
