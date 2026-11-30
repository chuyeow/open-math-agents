import EndpointMatching

namespace RocheRestart.HeightEnergy
open EndpointMatching (Follows)
open Finset

def potential (w : ℕ → ℝ) (s : Finset ℕ) :=
  (∑ a∈s, ∑ b∈s, w (a+b)) + ∑ a∈s, w (a+a)

lemma potential_insert (w : ℕ → ℝ) (s : Finset ℕ) (a : ℕ) (fresh : a∉s) :
    potential w (insert a s) = potential w s + 2 * ∑ b∈insert a s, w (a+b) := by
  simp only [potential,sum_insert fresh,sum_add_distrib]
  have swap : ∑ b∈s, w (b+a) = ∑ b∈s, w (a+b) := sum_congr rfl (fun b _ => by rw [Nat.add_comm])
  rw [swap]
  ring

/-- For a chosen z, every larger prime-sum neighbor was present by departure
time. A nonnegative weight supported on primes measures those comparisons. -/
lemma charge {n z : ℕ} (r : List ℕ) (root : n∈r)
    (move : OMA.S_oeis_a088643.next n r = some z)
    (w : ℕ → ℝ) (positive : ∀ p, 0≤w p) (supp : ∀ p, 0<w p → p.Prime) :
    ∑ b∈Ioc z n, w (r.getLast!+b) ≤ ∑ b∈r.toFinset, w (r.getLast!+b) := by
  classical
  let S := (Ioc z n).filter fun b => w (r.getLast!+b) ≠ 0
  have nonzero : (∑ b∈S, w (r.getLast!+b)) = ∑ b∈Ioc z n, w (r.getLast!+b) := by
    apply sum_subset (filter_subset ..)
    intro b bm out
    by_contra nz
    exact out (mem_filter.mpr ⟨bm,nz⟩)
  rw [← nonzero]
  apply sum_le_sum_of_subset_of_nonneg
  · intro b m
    obtain ⟨bm,nz⟩ := mem_filter.mp m
    obtain ⟨zb,bn⟩ := mem_Ioc.mp bm
    have pr := supp _ (lt_of_le_of_ne (positive _) (Ne.symm nz))
    by_contra absent
    have old : b∉r := fun m => absent (List.mem_toFinset.mpr m)
    have ne : b≠n := fun e => old (e ▸ root)
    obtain ⟨v,mv,ge⟩ := next_ge_candidate (n:=n) (u:=b) (by omega) (by omega) old
      (by rwa [Nat.add_comm])
    have eq := Option.some.inj (mv.symm.trans move)
    omega
  · exact fun _ _ _ => positive _

def height (n : ℕ) (ys : List ℕ) : ℝ := (ys.map fun z => ((n-z : ℕ) : ℝ)).sum

/-- Twice the sum of the distances below n is bounded by the internal
prime-edge weight of the prefix and the cumulative interval-count error. -/
theorem prefix_energy {n x : ℕ} (w : ℕ → ℝ) (error : ℝ)
    (positive : ∀ p, 0≤w p) (supp : ∀ p, 0<w p → p.Prime)
    (estimate : ∀ a≤n, ∀ z≤n, ((n-z : ℕ) : ℝ) ≤ (∑ b∈Ioc z n, w (a+b)) + error)
    (pre ys : List ℕ) (walk : Follows n (pre++[x]) ys) (root : n∈pre++[x])
    (distinct : (pre++x::ys).Nodup) (bounds : ∀ a∈pre++x::ys, a≤n) :
    2*height n ys + potential w pre.toFinset ≤
      potential w (pre++x::ys).toFinset + 2*ys.length*error := by
  induction ys generalizing pre x with
  | nil =>
    have fresh : x∉pre := fun m => (List.nodup_append.mp distinct).2.2 x m x (by simp) rfl
    have eq : (pre++[x]).toFinset = insert x pre.toFinset := by simp
    simp only [height,List.map_nil,List.sum_nil,mul_zero,zero_add,List.length_nil,Nat.cast_zero,
      zero_mul,add_zero,eq,potential_insert w _ _ (by simpa using fresh : x ∉ pre.toFinset)]
    have : 0 ≤ ∑ b∈insert x pre.toFinset, w (x+b) := sum_nonneg fun _ _ => positive _
    linarith
  | cons y ys ih =>
    let r := pre++[x]
    have root' : n∈r++[y] := List.mem_append_left _ root
    have later := ih r walk.2 root' (by simpa [r,List.append_assoc] using distinct)
      (by simpa [r,List.append_assoc] using bounds)
    have fresh : x∉pre := fun m => (List.nodup_append.mp distinct).2.2 x m x (by simp) rfl
    have eq : r.toFinset = insert x pre.toFinset := by simp [r]
    rw [eq,potential_insert w _ _ (by simpa using fresh)] at later
    have move := walk.1
    have bound := estimate x (bounds x (by simp)) y (legal_next move).1.le
    have used := charge r root move w positive supp
    have tip : r.getLast!=x := by simp [r]
    rw [tip,eq] at used
    simp only [height,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add_one] at *
    simp only [r,List.append_assoc,List.singleton_append] at later
    linarith

#print axioms prefix_energy
end RocheRestart.HeightEnergy
