import FiniteRows

namespace RocheRestart.CertifiedRows
open RocheRestart.FiniteRows
open OMA.S_oeis_a088643 (row)

/-- Bit i is set exactly for the primes below 2048. -/
private def table : ℕ := 0x8028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private lemma join {ok : ℕ → Bool} {a d : ℕ}
    (left : allBlock ok a d = true) (right : allBlock ok (a+2^d) d = true) :
    allBlock ok a (d+1) = true := Bool.and_eq_true_iff.mpr ⟨left,right⟩

set_option maxHeartbeats 2000000 in
private theorem primes : allBlock (primeTest table) 0 11 = true := by
  iterate 7 all_goals apply join
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 2000000 in
private theorem rows : allBlock (rowTest table) 0 10 = true := by
  iterate 6 all_goals apply join
  all_goals as_aux_lemma => decide +kernel

theorem through_1023 (n : ℕ) (pos : 1 ≤ n) (hi : n ≤ 1023) :
    (row n).toFinset = Finset.Icc 1 n :=
  through_block table 10 primes rows n (by norm_num; omega) pos

#print axioms through_1023
end RocheRestart.CertifiedRows
