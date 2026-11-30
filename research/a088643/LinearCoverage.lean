import GreedyDensity

namespace RocheRestart.LinearCoverage
open OMA.S_oeis_a088643 (row build)
open EndpointMatching (Follows)
open GreedyDensity (visited primes prefix_bound)
open Finset

/-- A fourth-moment estimate improves itself when the length doubles. All
variables are integer counts, so no rounding or square roots are needed. -/
lemma double_bound {n h k b C K : ℕ} (cost : 256*C≤K) (old : h^4 ≤ K*n^3*k)
    (expand : k*h^4 ≤ b^2*(C*n^3)) : (2*h)^4 ≤ K*n^3*b := by
  have square : ((2*h)^4)^2 ≤ (K*n^3*b)^2 := calc
    ((2*h)^4)^2 = 256*h^4*h^4 := by ring
    _ ≤ 256*(K*n^3*k)*h^4 := by gcongr
    _ = 256*K*n^3*(k*h^4) := by ring
    _ ≤ 256*K*n^3*(b^2*(C*n^3)) := Nat.mul_le_mul_left _ expand
    _ = (256*C)*(K*n^3*n^3*b^2) := by ring
    _ ≤ K*(K*n^3*n^3*b^2) := Nat.mul_le_mul_right _ cost
    _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp square

/-- Iteration begins with width w and ends within a factor two of the requested width. -/
private lemma double_to {n K W w₀ : ℕ} (v : ℕ → ℕ) (step : ∀ h, w₀≤h → 2*h≤W →
      h^4 ≤ K*n^3*v h → (2*h)^4 ≤ K*n^3*v (2*h))
    (w : ℕ) (wp : 0<w) (lo : w₀≤w) (hi : w≤W) (atW : w^4 ≤ K*n^3*v w) :
    ∃ u, u≤W ∧ W≤2*u ∧ u^4 ≤ K*n^3*v u := by
  by_cases can : 2*w≤W
  · exact double_to v step (2*w) (by omega) (by omega) can (step w lo can atW)
  · exact ⟨w,hi,by omega,atW⟩
termination_by W-w

/-- Published prime estimates enter through the energy and interval supply.
The conclusion bounds how much of any chosen interval has appeared in this prefix. -/
theorem density_of_seed {n l W w₀ L C : ℕ} (ys : List ℕ)
    (walk : Follows n [n] ys) (distinct : (n::ys).Nodup) (bounds : ∀ a∈n::ys, a≤n)
    (cap : l+W≤n) (positive : 0<w₀) (starts : w₀≤W)
    (energy : (primes n).addEnergy (primes n) * L^4 ≤ C*n^3)
    (supply : ∀ h, w₀≤h → 2*h≤W → ∃ d, h≤L*d ∧
      ∀ a≤n, d ≤ ((Ioc (l+h) (l+2*h)).filter fun b => (a+b).Prime).card)
    (seed : w₀^4 ≤ (256*C)*n^3*(visited l (l+w₀) (n::ys)).card) :
    W^4 ≤ 4096*C*n^3*(visited l (l+W) (n::ys)).card := by
  let v (h : ℕ) := (visited l (l+h) (n::ys)).card
  have step (h : ℕ) (lo : w₀≤h) (hi : 2*h≤W) (old : h^4 ≤ (256*C)*n^3*v h) :
      (2*h)^4 ≤ (256*C)*n^3*v (2*h) := by
    obtain ⟨d,width,allPr⟩ := supply h lo hi
    have growth := prefix_bound (l:=l) (by omega) (by omega) (by omega) ys walk distinct bounds allPr
    apply double_bound (C:=C) le_rfl old
    calc
      v h*h^4 ≤ v h*(L*d)^4 := by gcongr
      _ = (v h*d^4)*L^4 := by ring
      _ ≤ (v (2*h)^2*(primes n).addEnergy (primes n))*L^4 := Nat.mul_le_mul_right _ growth
      _ = v (2*h)^2*((primes n).addEnergy (primes n)*L^4) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ energy
  obtain ⟨u,uw,large,enough⟩ := double_to v step w₀ positive le_rfl starts seed
  have mono : v u ≤ v W := by
    apply card_le_card
    intro z zm
    obtain ⟨m,b⟩ := mem_inter.mp zm
    exact mem_inter.mpr ⟨m,Ioc_subset_Ioc_right (show l+u≤l+W by omega) b⟩
  calc
    W^4 ≤ (2*u)^4 := Nat.pow_le_pow_left large _
    _ = 16*u^4 := by ring
    _ ≤ 16*((256*C)*n^3*v u) := Nat.mul_le_mul_left _ enough
    _ = (4096*C*n^3)*v u := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ mono

/-- Finite forms of the prime count and fourth-moment estimates used at start n. -/
structure Estimates (n w₀ L C : ℕ) : Prop where
  pos : 0<w₀
  scale : L*w₀≤n
  constant : 0<C
  energy : (primes n).addEnergy (primes n)*L^4 ≤ C*n^3
  interval : ∀ l w, w₀≤w → l+w≤n → ∃ d, w≤L*d ∧
    ∀ a≤n, d ≤ ((Ioc l (l+w)).filter fun b => (a+b).Prime).card

private lemma seed_bound {n w₀ L C k : ℕ} (est : Estimates n w₀ L C)
    (within : w₀≤n) (neighbors : w₀≤L*k) : w₀^4 ≤ 256*C*n^3*k := calc
  w₀^4 = (w₀*w₀*w₀)*w₀ := by ring
  _ ≤ (w₀*w₀*w₀)*(L*k) := by gcongr
  _ = (w₀*w₀*(L*w₀))*k := by ring
  _ ≤ (n*n*n)*k := by gcongr;exact est.scale
  _ = 1*(n^3*k) := by ring
  _ ≤ (256*C)*(n^3*k) := by
    apply Nat.mul_le_mul_right
    have := est.constant
    omega
  _ = _ := by ring

/-- It suffices to have already visited one whole translated prime neighborhood
in the bottom slice of the interval. -/
theorem interval_from_neighbor {n l W w₀ L C a : ℕ} (est : Estimates n w₀ L C)
    (ys : List ℕ) (walk : Follows n [n] ys) (distinct : (n::ys).Nodup)
    (bounds : ∀ x∈n::ys, x≤n) (cap : l+W≤n) (starts : w₀≤W) (an : a≤n)
    (seed : ∀ b∈Ioc l (l+w₀), (a+b).Prime → b∈n::ys) :
    W^4 ≤ 4096*C*n^3*(visited l (l+W) (n::ys)).card := by
  apply density_of_seed ys walk distinct bounds cap est.pos starts est.energy
  · intro h lo hi
    simpa [show l+h+h=l+2*h by omega] using est.interval (l+h) h lo (by omega)
  · obtain ⟨d,size,allPr⟩ := est.interval l w₀ le_rfl (by omega)
    apply seed_bound est (by omega)
    apply size.trans
    apply Nat.mul_le_mul_left
    apply (allPr a an).trans
    apply Finset.card_le_card
    intro b bm
    obtain ⟨rb,p⟩ := mem_filter.mp bm
    exact mem_inter.mpr ⟨List.mem_toFinset.mpr (seed b rb p),rb⟩

/-- For a finished row, every neighbor of its endpoint has already been visited. -/
theorem row_interval {n l W w₀ L C : ℕ} (est : Estimates n w₀ L C)
    (cap : l+W≤n) (starts : w₀≤W) :
    W^4 ≤ 4096*C*n^3*(visited l (l+W) (row n)).card := by
  obtain ⟨ys,eq,walk⟩ := EndpointMatching.build_follows n n [n]
  change row n = n::ys at eq
  have pos := est.pos
  have bounds := build_bounds (n:=n) (f:=n) (r:=[n]) (by simp;omega)
  change ∀ x∈row n, 1≤x ∧ x≤n at bounds
  let t := (row n).getLast!
  have tm : t∈row n := mem_last_of_ne_nil (by simp [eq])
  have tn := (bounds t tm).2
  rw [eq]
  apply interval_from_neighbor est ys walk (eq ▸ row_nodup n)
    (fun x m => (bounds x (eq.symm ▸ m)).2) cap starts tn
  intro b bm prime
  rw [←eq]
  by_cases same : b=t
  · exact same ▸ tm
  obtain ⟨lo,hi⟩ := mem_Ioc.mp bm
  exact List.mem_of_mem_dropLast (EndpointMatching.terminal_neighbor (n:=n) (t:=t)
    rfl (by omega) (by omega) same (by rwa [Nat.add_comm]))

/-- The two numerical estimates above give a linear lower bound for the
original row, with an absolute factor whenever C is uniform. -/
theorem row_linear {n w₀ L C : ℕ} (est : Estimates n w₀ L C) (starts : w₀≤n) :
    n ≤ (4096*C)*(row n).toFinset.card := by
  have h := row_interval (l:=0) (W:=n) est (by omega) starts
  have card : (visited 0 (0+n) (row n)).card ≤ (row n).toFinset.card :=
    card_le_card inter_subset_left
  have np : 0<n := lt_of_lt_of_le est.pos starts
  apply Nat.le_of_mul_le_mul_left (show n^3*_ ≤ n^3*_ from ?_) (by positivity)
  calc
    n^3*n = n^4 := by ring
    _ ≤ _ := h
    _ ≤ 4096*C*n^3*(row n).toFinset.card := Nat.mul_le_mul_left _ card
    _ = _ := by ring

#print axioms row_interval
#print axioms row_linear
end RocheRestart.LinearCoverage
