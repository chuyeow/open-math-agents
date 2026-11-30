import PairCertificates
import OnePair

namespace RocheRestart.TwoPairs
open RocheRestart.OnePair (Nagura)
open RocheRestart.PairRepair (Absorbs extend_absorber)
open RocheRestart.PairCertificates (checkAbsorbs checkAbsorbs_sound)

private lemma large_supply (estimate : Nagura) {n a floor : ℕ}
    (large : 60≤n) (aSmall : a≤2) (gSmall : floor≤8) :
    ∀ x ∈ Finset.Icc (topPrime n-n) n,
      2 ≤ ((Finset.Icc a (topPrime n-n-1)).filter fun y => floor<y ∧ (x+y).Prime).card := by
  obtain ⟨t,tp,tlo,thi⟩ := estimate (5*n/3) (by omega)
  obtain ⟨np,pn,pp,cap⟩ := topPrime_spec n (by omega)
  have odd := tp.eq_two_or_odd
  have upper := cap t tp (by omega)
  intro x xm
  obtain ⟨low,high⟩ := Finset.mem_Icc.mp xm
  obtain ⟨p,pr,lp,mp⟩ := estimate (x+8) (by omega)
  obtain ⟨q,qr,pq,mq⟩ := estimate p (by omega)
  let s := (Finset.Icc a (topPrime n-n-1)).filter fun y => floor<y ∧ (x+y).Prime
  have inS {k} (prime : k.Prime) (lo : x+8<k) (hi : k≤q) : k-x∈s := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega,
      by rwa [show x+(k-x)=k by omega]⟩
  have sub : ({p-x,q-x} : Finset ℕ) ⊆ s :=
    Finset.insert_subset (inS pr lp pq.le) (Finset.singleton_subset_iff.mpr (inS qr (by omega) le_rfl))
  have count := Finset.card_le_card sub
  have diff : p-x ≠ q-x := by omega
  simpa [diff] using count

set_option maxHeartbeats 2000000 in
private lemma enough_even (estimate : Nagura) {n : ℕ} (hn : 20≤n) (even : n%2=0) :
    ∀ x ∈ Finset.Icc (topPrime n-n) n,
      2 ≤ ((Finset.Icc 1 (topPrime n-n-1)).filter fun y => 5<y ∧ (x+y).Prime).card := by
  by_cases big : 60≤n
  · exact large_supply estimate big (by decide) (by decide)
  · interval_cases n <;> first | omega | as_aux_lemma => decide +kernel

set_option maxHeartbeats 2000000 in
private lemma enough_odd (estimate : Nagura) {n : ℕ} (hn : 19≤n) (odd : n%2=1) :
    ∀ x ∈ Finset.Icc (topPrime n-n) n,
      2 ≤ ((Finset.Icc 2 (topPrime n-n-1)).filter fun y => 8<y ∧ (x+y).Prime).card := by
  by_cases big : 60≤n
  · exact large_supply estimate big (by decide) (by decide)
  · interval_cases n <;> first | omega | as_aux_lemma => decide +kernel

set_option maxHeartbeats 3000000 in
private lemma small_even {n : ℕ} (hn : n<20) (even : n%2=0) :
    Absorbs (Finset.Icc 1 n) 2 5 := by
  apply checkAbsorbs_sound
  interval_cases n <;> first | omega | as_aux_lemma => decide +kernel

set_option maxHeartbeats 3000000 in
private lemma small_odd {n : ℕ} (hn : n<19) (odd : n%2=1) :
    Absorbs (Finset.Icc 2 n) 2 8 := by
  apply checkAbsorbs_sound
  interval_cases n <;> first | omega | as_aux_lemma => decide +kernel

/-- Two opposite-parity pairs can be deleted arbitrarily above 5 in the first
interval and above 8 in the second. These cover both alternating row matchings. -/
theorem two_even (estimate : Nagura) (n : ℕ) (even : n%2=0) :
    Absorbs (Finset.Icc 1 n) 2 5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<20
    · exact small_even small even
    have h := topPrime_spec n (by omega)
    have p := h.2.2.1.eq_two_or_odd
    apply extend_absorber (Or.inl rfl) (by omega) (by omega)
    · exact ih _ (by omega) (by omega)
    · exact enough_even estimate (by omega) even

theorem two_odd (estimate : Nagura) (n : ℕ) (odd : n%2=1) :
    Absorbs (Finset.Icc 2 n) 2 8 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<19
    · exact small_odd small odd
    have h := topPrime_spec n (by omega)
    have p := h.2.2.1.eq_two_or_odd
    apply extend_absorber (Or.inr rfl) (by omega) (by omega)
    · exact ih _ (by omega) (by omega)
    · exact enough_odd estimate (by omega) odd

#print axioms two_even
#print axioms two_odd
end RocheRestart.TwoPairs
