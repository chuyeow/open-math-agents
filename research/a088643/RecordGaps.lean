import RecordBudget
namespace RocheRestart.RecordGaps
open OMA.S_oeis_a088643 (next)

/-- When a move sets a new record low, the distance it jumps over the
previous minimum is bounded by the following gap in the shifted primes. -/
theorem skipped_band {n m x : ℕ} {r : List ℕ} (mn : m≤n)
    (untouched : ∀ a, a < m → a∉r) (move : next n r=some x) :
    ∀ p, r.getLast! + x < p → p < r.getLast! + m → ¬p.Prime := by
  intro p lo hi prime
  let a := p-r.getLast!
  have ass : a+r.getLast!=p := Nat.sub_add_cancel (by omega)
  have xa : x<a := by dsimp [a];omega
  have am : a < m := by dsimp [a];omega
  obtain ⟨z,mv,az⟩ := next_ge_candidate (n:=n) (u:=a) (by omega) (by omega) (untouched _ am)
    (by rwa [ass])
  have eq := Option.some.inj (mv.symm.trans move)
  omega

/-- Starting at a record low u, take any two legal moves through v to w. If w
is below u, their prime sums v+u and v+w are consecutive primes. The
intermediate vertex may be above either of them. -/
theorem two_moves_from_record {n u v w : ℕ} {r : List ℕ} (record : ∀ a, a<u → a∉r)
    (tip : r.getLast!=u) (cap : u≤n)
    (mv : next n r=some v) (mw : next n (r++[v])=some w) :
    (v+w).Prime ∧ (v+u).Prime ∧ ∀ p, v+w<p → p<v+u → ¬p.Prime := by
  have vpos := (legal_next mv).2.1
  have wpos := (legal_next mw).2.1
  have ve := (legal_next mv).2.2.2
  have we := (legal_next mw).2.2.2
  have last : (r++[v]).getLast!=v := by simp
  rw [tip] at ve
  rw [last,Nat.add_comm] at we
  refine ⟨we,ve,?_⟩
  intro p lo hi prime
  let a := p-v
  have av : a+v=p := Nat.sub_add_cancel (by omega)
  have wa : w<a := by dsimp [a];omega
  have au : a<u := by dsimp [a];omega
  have diff : a≠v := by have := prime.eq_two_or_odd;omega
  have newA : a∉r++[v] := by simp [record a au,diff]
  obtain ⟨z,choose,big⟩ := next_ge_candidate (n:=n) (u:=a) (by omega) (by omega) newA
    (by rwa [last,av])
  have eq := Option.some.inj (choose.symm.trans mw)
  omega

#print axioms two_moves_from_record
end RocheRestart.RecordGaps
