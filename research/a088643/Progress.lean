import OMAStatements.S_oeis_a088643

namespace RocheRestart
open OMA.S_oeis_a088643 (row next build)

/-- Once a prefix has consumed the entire upper interval, future legal moves
depend only on the lower walk. -/
theorem next_after_upper {k n : ℕ} (hkn : k ≤ n) {p r : List ℕ}
    (hp : ∀ x, x ∈ p ↔ k < x ∧ x ≤ n) (hk : k ∈ r) :
    next n (p ++ r) = next k r := by
  have hlast : (p ++ r).getLast! = r.getLast! := by
    simp [List.getLast?_eq_some_getLast (List.ne_nil_of_mem hk)]
  let good := fun x : ℕ => decide (1 ≤ x ∧ x ∉ p ++ r ∧ (x + r.getLast!).Prime)
  have hrange : List.range n = List.range k ++ (List.range (n-k)).map (k + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le hkn]
  have hupper : (((List.range (n-k)).map (k + ·)).reverse.filter good) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [List.mem_reverse, List.mem_map, List.mem_range] at hx
    obtain ⟨i,hi,rfl⟩ := hx
    have used : k+i ∈ p ++ r := by
      rcases Nat.eq_zero_or_pos i with hz | hpos
      · simp [hz,hk]
      · exact List.mem_append_left _ ((hp _).mpr ⟨by omega, by omega⟩)
    simp only [good, used, not_true_eq_false, false_and, and_false, decide_false, Bool.false_eq_true, not_false_eq_true]
  unfold next
  rw [hlast]
  change ((List.range n).reverse.filter good).head? = _
  rw [hrange, List.reverse_append, List.filter_append, hupper, List.nil_append]
  apply congrArg List.head?
  apply List.filter_congr
  intro x hx
  have hlt := List.mem_range.mp (List.mem_reverse.mp hx)
  have hxp : x ∉ p := fun h => (Nat.not_lt_of_ge (Nat.le_of_lt hlt)) ((hp x).mp h).1
  simp [good,hxp]

theorem build_after_upper {k n : ℕ} (hkn : k ≤ n) {p : List ℕ}
    (hp : ∀ x, x ∈ p ↔ k < x ∧ x ≤ n) (fuel : ℕ) (r : List ℕ) (hk : k ∈ r) :
    build n fuel (p ++ r) = p ++ build k fuel r := by
  induction fuel generalizing r with
  | zero => rfl
  | succ f ih =>
    simp only [build, next_after_upper hkn hp hk]
    cases h : next k r with
    | none => rfl
    | some x =>
      simpa only [List.append_assoc] using ih (r ++ [x]) (by simp [hk])

lemma build_of_stuck {n : ℕ} {r : List ℕ} (h : next n r = none) (fuel : ℕ) :
    build n fuel r = r := by
  cases fuel <;> simp [build,h]

lemma build_add (n a b : ℕ) (r : List ℕ) :
    build n (a+b) r = build n b (build n a r) := by
  induction a generalizing r with
  | zero => simp [build]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [build]
    cases h : next n r with
    | none => exact (build_of_stuck h b).symm
    | some x => exact ih (r ++ [x])

theorem row_restart {k n : ℕ} (hkn : k ≤ n) {p : List ℕ}
    (hp : ∀ x, x ∈ p ↔ k < x ∧ x ≤ n)
    (hprefix : build n (n-k) [n] = p ++ [k]) :
    row n = p ++ row k := by
  unfold row
  calc
    build n n [n] = build n ((n-k)+k) [n] := by rw [Nat.sub_add_cancel hkn]
    _ = build n k (build n (n-k) [n]) := build_add _ _ _ _
    _ = p ++ build k k [k] := by
      rw [hprefix]
      exact build_after_upper hkn hp k [k] (by simp)

end RocheRestart

namespace RocheRestart
open OMA.S_oeis_a088643 (row next build)

lemma next_of_largest {n y : ℕ} {r : List ℕ}
    (hy : 1 ≤ y) (hyn : y < n) (hu : y ∉ r) (hp : (y + r.getLast!).Prime)
    (hmax : ∀ z, y < z → z < n → (z + r.getLast!).Prime → z ∈ r) :
    next n r = some y := by
  let good := fun z : ℕ => decide (1 ≤ z ∧ z ∉ r ∧ (z+r.getLast!).Prime)
  have hrange : List.range n =
      List.range (y+1) ++ (List.range (n-(y+1))).map ((y+1) + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le hyn]
  have discard : (((List.range (n-(y+1))).map ((y+1) + ·)).reverse.filter good) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    simp only [List.mem_reverse, List.mem_map, List.mem_range] at hz
    obtain ⟨i,hi,rfl⟩ := hz
    simp only [good, decide_eq_true_eq]
    rintro ⟨_,hnot,hprime⟩
    exact hnot (hmax _ (by omega) (by omega) hprime)
  change ((List.range n).reverse.filter good).head? = some y
  rw [hrange, List.reverse_append, List.filter_append, discard, List.nil_append]
  simp [List.range_succ, good, hy, hu, hp, -List.getLast!_eq_getLast?_getD]

/-- Each successive pair has entries k+2h−2j and k+1+2j. -/
theorem twin_trace (k h : ℕ)
    (hp : (2*k+2*h+1).Prime) (hq : (2*k+2*h-1).Prime)
    (hcap : ∀ z : ℕ, z.Prime → z < 2*(k+2*h) → z ≤ 2*k+2*h+1)
    (i : ℕ) (hi : i ≤ h) (hpos : 1 ≤ k+2*h-2*i) :
    ∃ pre : List ℕ, build (k+2*h) (2*i) [k+2*h] = pre ++ [k+2*h-2*i] ∧
      ∀ z, z ∈ pre ↔ ∃ j < i, z = k+2*h-2*j ∨ z = k+1+2*j := by
  let N := k+2*h
  let A := fun i : ℕ => N-2*i
  let B := fun i : ℕ => k+1+2*i
  have trace : ∀ i, i ≤ h → 1 ≤ A i → ∃ pre : List ℕ,
      build N (2*i) [N] = pre ++ [A i] ∧
      ∀ z, z ∈ pre ↔ ∃ j < i, z = A j ∨ z = B j := by
    intro i
    induction i with
    | zero =>
      intro _ _
      exact ⟨[], by simp [build,A], by simp⟩
    | succ i ih =>
      intro hi hpos
      change 1 ≤ k+2*h-2*(i+1) at hpos
      obtain ⟨pre,hr,hpre⟩ := ih (by omega) (by dsimp [A,N]; omega)
      have forward : next N (pre ++ [A i]) = some (B i) := by
        apply next_of_largest
        · dsimp [B]; omega
        · dsimp [N,B]; omega
        · simp only [List.mem_append, List.mem_singleton, hpre, not_or]
          constructor
          · rintro ⟨j,hj,e | e⟩ <;> dsimp [A,B,N] at e <;> omega
          · dsimp [A,B,N]; omega
        · simpa only [List.getLast!_eq_getLast?_getD,List.getLast?_append,
              List.getLast?_singleton,Option.some_or,Option.getD_some,
              show B i + A i = 2*k+2*h+1 by dsimp [A,B,N]; omega] using hp
        · intro z hz hzn hzprime
          simp at hzprime
          have bound := hcap _ hzprime (by dsimp [A,N] at *; omega)
          dsimp [A,B,N] at *
          omega
      have back : next N ((pre ++ [A i]) ++ [B i]) = some (A (i+1)) := by
        apply next_of_largest
        · dsimp [A,N]; omega
        · dsimp [A,N]; omega
        · simp only [List.mem_append,List.mem_singleton,hpre,not_or]
          refine ⟨⟨?_,?_⟩,?_⟩
          · rintro ⟨j,hj,e | e⟩ <;> dsimp [A,B,N] at e <;> omega
          · dsimp [A,N]; omega
          · dsimp [A,B,N]; omega
        · have sum : A (i+1) + B i = 2*k+2*h-1 := by dsimp [A,B,N]; omega
          simpa [sum] using hq
        · intro z hz hzn hzprime
          simp at hzprime
          have bound := hcap _ hzprime (by dsimp [B,N] at *; omega)
          have odd := hzprime.eq_two_or_odd
          have eq : z = A i := by dsimp [A,B,N] at *; omega
          simp [eq]
      refine ⟨(pre ++ [A i]) ++ [B i], ?_, ?_⟩
      · rw [show 2*(i+1) = 2*i + 2 by omega, build_add, hr]
        simp only [build,forward,back]
      · intro z
        simp only [List.mem_append,List.mem_singleton,hpre]
        constructor
        · rintro ((⟨j,hj,e⟩ | e) | e)
          · exact ⟨j,by omega,e⟩
          · exact ⟨i,by omega,Or.inl e⟩
          · exact ⟨i,by omega,Or.inr e⟩
        · rintro ⟨j,hj,e⟩
          rcases Nat.lt_or_ge j i with hji | hji
          · exact Or.inl (Or.inl ⟨j,hji,e⟩)
          · have heq : j=i := by omega
            subst j
            rcases e with e | e
            · exact Or.inl (Or.inr e)
            · exact Or.inr e
  exact trace i hi hpos

/-- If the largest prime below 2n has a twin two below it, the greedy walk
consumes an entire top interval before restarting. Write the lower start as
k and the upper one as N = k+2h. -/
theorem twin_block (k h : ℕ) (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hp : (2*k+2*h+1).Prime) (hq : (2*k+2*h-1).Prime)
    (hcap : ∀ z : ℕ, z.Prime → z < 2*(k+2*h) → z ≤ 2*k+2*h+1) :
    ∃ block : List ℕ, (∀ z, z ∈ block ↔ k < z ∧ z ≤ k+2*h) ∧
      row (k+2*h) = block ++ row k := by
  let N := k+2*h
  let A := fun i : ℕ => N-2*i
  let B := fun i : ℕ => k+1+2*i
  obtain ⟨pre,hr,hpre⟩ := twin_trace k h hp hq hcap h (by rfl) (by omega)
  have covers : ∀ z, z ∈ pre ↔ k < z ∧ z ≤ N := by
    intro z
    rw [hpre]
    constructor
    · rintro ⟨j,hj,e | e⟩ <;> dsimp [A,B,N] at * <;> omega
    · rintro ⟨hz,hzn⟩
      by_cases heven : (N-z)%2=0
      · exact ⟨(N-z)/2,by dsimp [N] at *; omega,Or.inl (by dsimp [A,N] at *; omega)⟩
      · exact ⟨(z-k-1)/2,by dsimp [N] at *; omega,Or.inr (by dsimp [B,N] at *; omega)⟩
  refine ⟨pre,covers,row_restart (n := N) (k := k) (by dsimp [N]; omega) covers ?_⟩
  rw [show N-k=2*h by dsimp [N]; omega]
  simpa only [Nat.add_sub_cancel] using hr

end RocheRestart

namespace RocheRestart
open OMA.S_oeis_a088643 (row next build)

lemma legal_next {n m : ℕ} {r : List ℕ} (h : next n r = some m) :
    m < n ∧ 1 ≤ m ∧ m ∉ r ∧ (m+r.getLast!).Prime := by
  unfold next at h
  have hm := List.mem_filter.mp (List.mem_of_head? h)
  simpa using hm

/-- The fuel in the OEIS definition suffices to reach a genuine stopping point. -/
lemma stopped_of_remaining_le (n f : ℕ) (r : List ℕ)
    (hsize : ((Finset.range n) \ r.toFinset).card ≤ f) :
    next n (build n f r) = none := by
  induction f generalizing r with
  | zero =>
    change next n r = none
    cases h : next n r with
    | none => rfl
    | some z =>
      obtain ⟨hlt,_,hz,_⟩ := legal_next h
      have hm : z ∈ (Finset.range n) \ r.toFinset := by simp [hlt,hz]
      have := Finset.card_pos.mpr ⟨z,hm⟩
      omega
  | succ f ih =>
    simp only [build]
    cases h : next n r with
    | none => exact h
    | some z =>
      obtain ⟨hlt,_,hz,_⟩ := legal_next h
      have hm : z ∈ (Finset.range n) \ r.toFinset := by simp [hlt,hz]
      have remove : Finset.range n \ (r++[z]).toFinset =
          ((Finset.range n) \ r.toFinset).erase z := by
        ext a
        simp [and_left_comm]
      apply ih
      rw [remove, Finset.card_erase_of_mem hm]
      omega

theorem row_stopped (n : ℕ) : next n (row n) = none := by
  apply stopped_of_remaining_le
  exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range n)

lemma mem_build {x n f : ℕ} {r : List ℕ} (hx : x ∈ r) : x ∈ build n f r := by
  induction f generalizing r with
  | zero => exact hx
  | succ f ih =>
    simp only [build]
    cases h : next n r with
    | none => exact hx
    | some => exact ih (by simp [hx])

lemma forced_mate {n x y p : ℕ} {r : List ℕ}
    (hxn : x ≤ n) (hy : 1 ≤ y) (hyn : y ≤ n) (hp : p.Prime) (hs : x+y=p)
    (hcap : ∀ q : ℕ, q.Prime → q < 2*n → q ≤ p)
    (hn : n ∈ r) (habs : y ∉ r) (hlast : r.getLast! = x) :
    next n r = some y := by
  have hlt : y < n := by
    by_contra! he
    have : y=n := by omega
    exact habs (this ▸ hn)
  apply next_of_largest hy hlt habs
  · rwa [hlast,Nat.add_comm,hs]
  · intro z hyz hzn hq
    rw [hlast] at hq
    have := hcap _ hq (by omega)
    omega

lemma pending_mate {n x y p : ℕ}
    (hxn : x ≤ n) (hy : 1 ≤ y) (hyn : y ≤ n) (hp : p.Prime) (hs : x+y=p)
    (hcap : ∀ q : ℕ, q.Prime → q < 2*n → q ≤ p)
    (f : ℕ) (r : List ℕ) (hn : n ∈ r)
    (pending : x ∈ r → y ∉ r → r.getLast! = x) :
    x ∈ build n f r → y ∉ build n f r → (build n f r).getLast! = x := by
  induction f generalizing r with
  | zero => exact pending
  | succ f ih =>
    simp only [build]
    cases h : next n r with
    | none => exact pending
    | some z =>
      apply ih (r ++ [z]) (by simp [hn])
      intro hx hy'
      simp only [List.mem_append,List.mem_singleton] at hx hy'
      rcases hx with old | same
      · have hyold : y ∉ r := fun h => hy' (Or.inl h)
        have hforce := forced_mate hxn hy hyn hp hs hcap hn hyold (pending old hyold)
        rw [h] at hforce
        exact (hy' (Or.inr (Option.some.inj hforce).symm)).elim
      · simp [same]

/-- Every pair whose sum is the largest available prime is visited together
or omitted together, even if the greedy row were to terminate early. -/
theorem top_pair {n x y p : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n)
    (hy : 1 ≤ y) (hyn : y ≤ n) (hp : p.Prime) (hs : x+y=p)
    (hcap : ∀ q : ℕ, q.Prime → q < 2*n → q ≤ p) :
    x ∈ row n ↔ y ∈ row n := by
  suffices half : ∀ a b : ℕ, a ≤ n → 1 ≤ b → b ≤ n → a+b=p →
      a ∈ row n → b ∈ row n by
    exact ⟨half x y hxn hy hyn hs,half y x hyn hx hxn (by omega)⟩
  intro a b han hb hbn heq ha
  by_contra hmiss
  have pend : a ∈ [n] → b ∉ [n] → [n].getLast! = a := by simp; tauto
  have hlast := pending_mate han hb hbn hp heq hcap n [n] (by simp) pend ha hmiss
  have hn : n ∈ row n := mem_build (by simp)
  have hm := forced_mate han hb hbn hp heq hcap hn hmiss hlast
  rw [row_stopped] at hm
  contradiction

end RocheRestart

namespace RocheRestart
open OMA.S_oeis_a088643 (row next build)

lemma build_bounds {n f : ℕ} {r : List ℕ} (hb : ∀ x ∈ r, 1 ≤ x ∧ x ≤ n) :
    ∀ x ∈ build n f r, 1 ≤ x ∧ x ≤ n := by
  induction f generalizing r with
  | zero => exact hb
  | succ f ih =>
    simp only [build]
    cases hn : next n r with
    | none => exact hb
    | some z =>
      apply ih
      intro x hx
      simp only [List.mem_append,List.mem_singleton] at hx
      rcases hx with old | rfl
      · exact hb _ old
      · obtain ⟨hlt,hpos,_⟩ := legal_next hn
        exact ⟨hpos,by omega⟩

theorem twin_boundary (h : ℕ) (hh : 1 ≤ h) (hp : (2*h+1).Prime) (hq : (2*h-1).Prime)
    (hcap : ∀ z : ℕ, z.Prime → z < 2*(2*h) → z ≤ 2*h+1) :
    (row (2*h)).toFinset = Finset.Icc 1 (2*h) := by
  have trace := twin_trace 0 h (by simpa using hp) (by simpa using hq)
    (by simpa using hcap) (h-1) (by omega) (by omega)
  simp only [Nat.zero_add] at trace
  obtain ⟨pre,hr,hpre⟩ := trace
  rw [show 2*h-2*(h-1)=2 by omega] at hr
  have extrow : row (2*h) = build (2*h) 2 (pre ++ [2]) := by
    unfold row
    calc
      _ = build (2*h) (2*(h-1)+2) [2*h] := by rw [show 2*(h-1)+2=2*h by omega]
      _ = _ := by rw [build_add,hr]
  have incl : ∀ x ∈ pre ++ [2], x ∈ row (2*h) := by
    intro x hx
    rw [extrow]
    exact mem_build hx
  have lastOdd : 2*h-1 ∈ row (2*h) :=
    (top_pair (x:=2) (y:=2*h-1) (by omega) (by omega) (by omega) (by omega)
      hp (by omega) hcap).mp (incl 2 (by simp))
  ext x
  simp only [List.mem_toFinset,Finset.mem_Icc]
  constructor
  · exact build_bounds (r := [2*h]) (by simp; omega) x
  · rintro ⟨hlo,hhi⟩
    by_cases he : x=2
    · subst x; exact incl _ (by simp)
    by_cases ho : x=2*h-1
    · rwa [ho]
    apply incl
    apply List.mem_append_left
    apply (hpre x).mpr
    by_cases even : x%2=0
    · exact ⟨(2*h-x)/2,by omega,Or.inl (by omega)⟩
    · exact ⟨(x-1)/2,by omega,Or.inr (by omega)⟩

theorem twin_covered_of_smaller {n p : ℕ} (hn : 2 ≤ n) (hnp : n < p) (hp_lt : p < 2*n)
    (hp : p.Prime) (hq : (p-2).Prime)
    (hcap : ∀ z : ℕ, z.Prime → z < 2*n → z ≤ p)
    (smaller : ∀ k < n, 1 ≤ k → (row k).toFinset = Finset.Icc 1 k) :
    (row n).toFinset = Finset.Icc 1 n := by
  let k := p-n-1
  let h := (n-k)/2
  have odd := hp.eq_two_or_odd
  have nh : n=k+2*h := by dsimp [k,h]; omega
  have hf : 1 ≤ h := by dsimp [h,k]; omega
  have ph : p=2*k+2*h+1 := by dsimp [h,k]; omega
  have qt : p-2=2*k+2*h-1 := by omega
  by_cases empty : k=0
  · have ne : n=2*h := by omega
    rw [ne]
    apply twin_boundary h hf
    · rwa [show 2*h+1=p by omega]
    · rwa [show 2*h-1=p-2 by omega]
    · simpa only [ne,show p=2*h+1 by omega] using hcap
  obtain ⟨pre,hpre,hwalk⟩ := twin_block k h (by omega) hf
    (ph ▸ hp) (qt ▸ hq) (by simpa only [← nh, ← ph] using hcap)
  have hkrow := smaller k (by omega) (by omega)
  ext x
  rw [nh,hwalk,List.toFinset_append,hkrow]
  simp only [Finset.mem_union,List.mem_toFinset,Finset.mem_Icc,hpre]
  omega

end RocheRestart

namespace RocheRestart
open OMA.S_oeis_a088643 (row next build)

def topPrime (n : ℕ) := Nat.findGreatest Nat.Prime (2*n-1)

lemma topPrime_spec (n : ℕ) (hn : 2 ≤ n) :
    n < topPrime n ∧ topPrime n < 2*n ∧ (topPrime n).Prime ∧
      ∀ q : ℕ, q.Prime → q < 2*n → q ≤ topPrime n := by
  obtain ⟨w,hw,hnw,hwb⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hwo := hw.eq_two_or_odd
  have hwbound : w ≤ 2*n-1 := by omega
  have hpbound := Nat.findGreatest_le (P := Nat.Prime) (2*n-1)
  exact ⟨lt_of_lt_of_le hnw (Nat.le_findGreatest hwbound hw),
    by unfold topPrime; omega, Nat.findGreatest_spec hwbound hw,
    fun q hq hl => Nat.le_findGreatest (by omega) hq⟩

lemma predecessor_complete {m : ℕ} (hm : 1 ≤ m) (hp : (2*m+1).Prime)
    (hsmall : (row m).toFinset = Finset.Icc 1 m) :
    (row (m+1)).toFinset = Finset.Icc 1 (m+1) := by
  have step : next (m+1) [m+1] = some m := by
    apply next_of_largest hm (by omega) (by simp)
    · simpa [show m+(m+1)=2*m+1 by omega] using hp
    · omega
  have hpref : build (m+1) ((m+1)-m) [m+1] = [m+1] ++ [m] := by
    simp [build,step]
  have rows := row_restart (n:=m+1) (k:=m) (by omega) (p:=[m+1])
    (by intro x; simp; omega) hpref
  ext x
  rw [rows,List.toFinset_append,hsmall]
  simp only [Finset.mem_union,List.mem_toFinset,List.mem_singleton,Finset.mem_Icc]
  omega

/-- These are exactly the cases still needed for a proof covering every start. -/
theorem remaining_iff :
    (∀ n : ℕ, 1 ≤ n → (row n).toFinset = Finset.Icc 1 n) ↔
    (∀ n : ℕ, 2 ≤ n → ¬ (2*n-1).Prime → ¬ (topPrime n-2).Prime →
        (row n).toFinset = Finset.Icc 1 n) := by
  constructor
  · intro full n hn _ _
    exact full n (by omega)
  · intro residual n
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro hn
      by_cases one : n=1
      · subst n; decide
      have hn2 : 2 ≤ n := by omega
      by_cases hp : (2*n-1).Prime
      · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
        exact predecessor_complete (by omega) (by rwa [show 2*m+1=2*(m+1)-1 by omega])
          (smaller m (by omega) (by omega))
      by_cases twin : (topPrime n-2).Prime
      · obtain ⟨low,high,prime,cap⟩ := topPrime_spec n hn2
        exact twin_covered_of_smaller hn2 low high prime twin cap smaller
      exact residual n hn2 hp twin

example : row 18 = [18,13,16,15,14,17] ++ row 12 := by decide
example : row 13 = [13,10,9,8,11,12] ++ row 7 := by decide
/-- Removing the two outer pairs from row 13 does not reproduce row 9. -/
example : (row 13).filter (· ≤ 9) ≠ row 9 := by decide
example : (row 13).filter (· ≤ 9) = [9,8,7,6,5,2,3,4,1] := by decide

#print axioms remaining_iff
#print axioms twin_covered_of_smaller
#print axioms row_stopped
#print axioms top_pair
end RocheRestart

namespace RocheRestart
open OMA.S_oeis_a088643 (row next build)

/-- A list of offset moves certifies a greedy walk within one translated interval.
The table reads the sum of the two offsets. Offsets start at zero. -/
def BandTrace (width : ℕ) (good : ℕ → Bool) (r : List ℕ) : List ℕ → Bool
  | [] => true
  | y :: ys =>
    decide (y < width ∧ y ∉ r) && good (y+r.getLast!) &&
    (List.range width).all (fun z =>
      decide (z ≤ y ∨ z ∈ r) || !good (z+r.getLast!)) &&
    BandTrace width good (r++[y]) ys

/-- A checker on offsets only needs the prime sums in the top interval. -/
theorem band_sound (k w : ℕ) (hk : 1 ≤ k) (good : ℕ → Bool)
    (agree : ∀ i < w, ∀ j ≤ w, i ≠ j → (good (i+j) = true ↔ (2*k+(i+j)).Prime))
    (r ys : List ℕ) (hbound : ∀ x ∈ r, x ≤ w) (hne : r ≠ [])
    (verified : BandTrace w good r ys = true) :
    build (k+w) ys.length (r.map (k+·)) = (r++ys).map (k+·) := by
  induction ys generalizing r with
  | nil => simp [build]
  | cons y ys ih =>
    simp only [BandTrace,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      Bool.or_eq_true,Bool.not_eq_true'] at verified
    obtain ⟨⟨⟨⟨hyw,hnew⟩,hprime⟩,hmax⟩,htail⟩ := verified
    have hmem : r.getLast! ∈ r := by
      simp [List.getLast?_eq_some_getLast hne]
    have hlast : (r.map (k+·)).getLast! = k+r.getLast! := by
      simp [List.getLast?_eq_some_getLast hne,List.getLast?_map]
    have chosen : next (k+w) (r.map (k+·)) = some (k+y) := by
      apply next_of_largest (by omega) (by omega)
      · simpa using hnew
      · rw [hlast,show k+y+(k+r.getLast!)=2*k+(y+r.getLast!) by omega]
        exact (agree _ hyw _ (hbound _ hmem) (fun eq => hnew (eq ▸ hmem))).mp hprime
      · intro z hz hzw hzprime
        obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ z by omega)
        by_contra no
        have nt : t ∉ r := by simpa using no
        have neq : t ≠ r.getLast! := fun eq => nt (eq ▸ hmem)
        have hg : good (t+r.getLast!) = true := by
          apply (agree t (by omega) _ (hbound _ hmem) neq).mpr
          rwa [hlast,show k+t+(k+r.getLast!)=2*k+(t+r.getLast!) by omega] at hzprime
        have hm := hmax t (List.mem_range.mpr (by omega))
        simp [nt,hg,show ¬ t ≤ y by omega, -List.getLast!_eq_getLast?_getD] at hm
    simp only [List.length_cons,build,chosen]
    have hbound' : ∀ x ∈ r++[y], x ≤ w := by
      intro x hx
      simp only [List.mem_append,List.mem_singleton] at hx
      rcases hx with old | rfl
      · exact hbound _ old
      · omega
    simpa [List.append_assoc] using ih (r++[y]) hbound' (by simp) htail

/-- Row 13 illustrates this six-move family of genuinely non-twin starts. -/
theorem six_move_block (k : ℕ) (hk : 1 ≤ k)
    (prime3 : (2*k+3).Prime) (prime5 : (2*k+5).Prime) (prime9 : (2*k+9).Prime)
    (comp7 : ¬ (2*k+7).Prime) (comp11 : ¬ (2*k+11).Prime) :
    row (k+6) = [k+6,k+3,k+2,k+1,k+4,k+5] ++ row k := by
  let good := fun a : ℕ => decide (a = 1 ∧ (2*k+1).Prime ∨ a = 3 ∨ a = 5 ∨ a = 9)
  have agree : ∀ i < 6, ∀ j ≤ 6, i ≠ j →
      (good (i+j) = true ↔ (2*k+(i+j)).Prime) := by
    intro i hi j hj hne
    let t := i+j
    change good t = true ↔ (2*k+t).Prime
    have ht : 0<t := by dsimp [t]; omega
    have hu : t ≤ 11 := by dsimp [t]; omega
    have odd : (2*k+t).Prime → t%2=1 := by
      intro hp
      have := hp.eq_two_or_odd
      omega
    interval_cases t <;> simp_all [good]
  have trace : BandTrace 6 good [6] [3,2,1,4,5,0] = true := by
    by_cases h : (2*k+1).Prime <;> simp only [good,h] <;> decide
  have run := band_sound k 6 hk good agree [6] [3,2,1,4,5,0]
    (by simp) (by decide) trace
  have members : ∀ x, x ∈ [k+6,k+3,k+2,k+1,k+4,k+5] ↔ k<x ∧ x≤k+6 := by
    intro x
    simp
    omega
  apply row_restart (by omega) members
  simpa using run

end RocheRestart

#print axioms RocheRestart.band_sound
#print axioms RocheRestart.six_move_block

namespace RocheRestart
open OMA.S_oeis_a088643 (row build next)

/-- A single larger prime can reverse the whole neighboring twin-prime block. -/
theorem reversed_twin_block (k h : ℕ) (hk : 1 ≤ k) (hh : 2 ≤ h)
    (hp : (2*k+4*h+1).Prime) (hq : (2*k+2*h+1).Prime) (hr : (2*k+2*h-1).Prime)
    (cap : ∀ z : ℕ, z.Prime → z < 2*(k+2*h+2) → z ≤ 2*k+2*h+1 ∨ z = 2*k+4*h+1) :
    ∃ block : List ℕ, (∀ z, z ∈ block ↔ k < z ∧ z ≤ k+2*h+2) ∧
      row (k+2*h+2) = block ++ row k := by
  let N := k+2*h+2
  let B := fun i : ℕ => k+2*h-1-2*i
  let A := fun i : ℕ => k+2+2*i
  have trace : ∀ i < h, ∃ pre : List ℕ,
      build N (1+2*i) [N] = pre ++ [B i] ∧
      ∀ z, z ∈ pre ↔ z=N ∨ ∃ j < i, z=B j ∨ z=A j := by
    intro i
    induction i with
    | zero =>
      intro _
      have step : next N [N] = some (B 0) := by
        apply next_of_largest
        · dsimp [B]; omega
        · dsimp [N,B]; omega
        · simp [B,N]; omega
        · simpa [show B 0+N=2*k+4*h+1 by dsimp [N,B]; omega] using hp
        · intro z hz hzn hzprime
          simp at hzprime
          have bound := cap _ hzprime (by dsimp [N] at *; omega)
          dsimp [B,N] at *
          omega
      exact ⟨[N],by simp [build,step],by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨pre,hpre,hmem⟩ := ih (by omega)
      have first : next N (pre++[B i]) = some (A i) := by
        apply next_of_largest
        · dsimp [A]; omega
        · dsimp [A,N]; omega
        · simp only [List.mem_append,List.mem_singleton,hmem,not_or]
          refine ⟨⟨?_,?_⟩,?_⟩
          · dsimp [A,N]; omega
          · rintro ⟨j,hj,e | e⟩ <;> dsimp [A,B] at e <;> omega
          · dsimp [A,B]; omega
        · simpa [show A i+B i=2*k+2*h+1 by dsimp [A,B]; omega] using hq
        · intro z hz hzn hzprime
          simp at hzprime
          have bound := cap _ hzprime (by dsimp [B,N] at *; omega)
          dsimp [B,A,N] at *
          omega
      have second : next N ((pre++[B i])++[A i]) = some (B (i+1)) := by
        apply next_of_largest
        · dsimp [B]; omega
        · dsimp [B,N]; omega
        · simp only [List.mem_append,List.mem_singleton,hmem,not_or]
          refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
          · dsimp [B,N]; omega
          · rintro ⟨j,hj,e | e⟩ <;> dsimp [A,B] at e <;> omega
          · dsimp [B]; omega
          · dsimp [B,A]; omega
        · simpa [show B (i+1)+A i=2*k+2*h-1 by dsimp [A,B]; omega] using hr
        · intro z hz hzn hzprime
          simp at hzprime
          have bound := cap _ hzprime (by dsimp [A,N] at *; omega)
          have odd := hzprime.eq_two_or_odd
          have eq : z=B i := by dsimp [A,B,N] at *; omega
          simp [eq]
      refine ⟨(pre++[B i])++[A i],?_,?_⟩
      · rw [show 1+2*(i+1)=(1+2*i)+2 by omega, build_add,hpre]
        simp only [build,first,second]
      · intro z
        simp only [List.mem_append,List.mem_singleton,hmem]
        constructor
        · rintro (((en | ⟨j,hj,e⟩) | e) | e)
          · exact Or.inl en
          · exact Or.inr ⟨j,by omega,e⟩
          · exact Or.inr ⟨i,by omega,Or.inl e⟩
          · exact Or.inr ⟨i,by omega,Or.inr e⟩
        · rintro (en | ⟨j,hj,e⟩)
          · exact Or.inl (Or.inl (Or.inl en))
          · rcases Nat.lt_or_ge j i with lim | lim
            · exact Or.inl (Or.inl (Or.inr ⟨j,lim,e⟩))
            · have : j=i := by omega
              subst j
              rcases e with e | e
              · exact Or.inl (Or.inr e)
              · exact Or.inr e
  obtain ⟨pre,hpre,hmem⟩ := trace (h-1) (by omega)
  have bend : B (h-1)=k+1 := by dsimp [B]; omega
  rw [bend] at hpre
  have known : ∀ z ∈ pre, z=N ∨ k+1<z ∧ z<N-1 ∧ z ≠ N-2 := by
    intro z hz
    rw [hmem] at hz
    rcases hz with e | ⟨j,hj,e | e⟩
    · exact Or.inl e
    · right; dsimp [B,N] at *; omega
    · dsimp [A,N] at *
      omega
  have finalQ : next N (pre++[k+1]) = some (N-2) := by
    apply next_of_largest (by dsimp [N]; omega) (by dsimp [N]; omega)
    · simp only [List.mem_append,List.mem_singleton,not_or]
      exact ⟨fun e => by have := known _ e; dsimp [N] at *; omega,by dsimp [N]; omega⟩
    · simpa [show N-2+(k+1)=2*k+2*h+1 by dsimp [N]; omega] using hq
    · intro z hz hn hzprime
      simp at hzprime
      have bound := cap _ hzprime (by dsimp [N] at *; omega)
      dsimp [N] at *; omega
  have finalP : next N ((pre++[k+1])++[N-2]) = some (N-1) := by
    apply next_of_largest (by dsimp [N]; omega) (by dsimp [N]; omega)
    · simp only [List.mem_append,List.mem_singleton,not_or]
      refine ⟨⟨fun e => ?_,by dsimp [N]; omega⟩,by dsimp [N]; omega⟩
      have := known _ e; dsimp [N] at *; omega
    · simpa [show N-1+(N-2)=2*k+4*h+1 by dsimp [N]; omega] using hp
    · omega
  have finish : next N (((pre++[k+1])++[N-2])++[N-1]) = some k := by
    apply next_of_largest hk (by dsimp [N]; omega)
    · simp only [List.mem_append,List.mem_singleton,not_or]
      refine ⟨⟨⟨fun e => ?_,by omega⟩,by dsimp [N]; omega⟩,by dsimp [N]; omega⟩
      have := known _ e; dsimp [N] at *; omega
    · simpa [show k+(N-1)=2*k+2*h+1 by dsimp [N]; omega] using hq
    · intro z hz hzn hzprime
      simp at hzprime
      have bound := cap _ hzprime (by dsimp [N] at *; omega)
      have eq : z=N-2 := by dsimp [N] at *; omega
      simp [eq]
  let block := ((pre++[k+1])++[N-2])++[N-1]
  have covers : ∀ z, z ∈ block ↔ k<z ∧ z≤N := by
    intro z
    simp only [block,List.mem_append,List.mem_singleton,hmem]
    constructor
    · rintro ((((e | ⟨j,hj,e | e⟩) | e) | e) | e) <;> dsimp [N,A,B] at * <;> omega
    · rintro ⟨hz,hnz⟩
      by_cases special : z=N ∨ z=k+1 ∨ z=N-2 ∨ z=N-1
      · tauto
      apply Or.inl; apply Or.inl; apply Or.inl; apply Or.inr
      by_cases even : (z-k)%2=0
      · exact ⟨(z-k-2)/2,by dsimp [N] at *; omega,Or.inr (by dsimp [A]; omega)⟩
      · exact ⟨(k+2*h-1-z)/2,by dsimp [N] at *; omega,Or.inl (by dsimp [B,N] at *; omega)⟩
  refine ⟨block,covers,row_restart (n:=N) (k:=k) (by dsimp [N]; omega) covers ?_⟩
  rw [show N-k=(1+2*(h-1))+3 by dsimp [N]; omega,build_add,hpre]
  simp only [build,finalQ,finalP,finish]
  rfl

end RocheRestart

example : OMA.S_oeis_a088643.row 20 =
    [20,17,14,15,16,13,18,19] ++ OMA.S_oeis_a088643.row 12 := by decide
#print axioms RocheRestart.reversed_twin_block

namespace RocheRestart

open OMA.S_oeis_a088643 (next build row)

/-- Any eligible unused value gives a lower bound on the actual choice. -/
theorem next_ge_candidate {n u : ℕ} {r : List ℕ}
    (hu : 1 ≤ u) (hun : u < n) (hf : u ∉ r) (hp : (u+r.getLast!).Prime) :
    ∃ z, next n r = some z ∧ u ≤ z := by
  let s := (Finset.range n).filter fun a => 1 ≤ a ∧ a ∉ r ∧ (a+r.getLast!).Prime
  have umem : u ∈ s := by simp [s,hun,hu,hf,hp, -List.getLast!_eq_getLast?_getD]
  let z := s.max' ⟨u,umem⟩
  have zmem := s.max'_mem ⟨u,umem⟩
  change z ∈ s at zmem
  simp only [s,Finset.mem_filter,Finset.mem_range] at zmem
  refine ⟨z,next_of_largest zmem.2.1 zmem.1 zmem.2.2.1 zmem.2.2.2 ?_, s.le_max' u umem⟩
  intro a hza han ha
  by_contra hu'
  have amem : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr han,by omega,hu',ha⟩
  exact (Nat.not_lt_of_ge (s.le_max' a amem)) hza

lemma mem_last_of_ne_nil {r : List ℕ} (hr : r ≠ []) : r.getLast! ∈ r := by
  simp [List.getLast?_eq_some_getLast hr]

lemma count_decompose (test : ℕ → Bool) {r : List ℕ} (hr : r ≠ []) :
    r.countP test = r.dropLast.countP test + (if test r.getLast! then 1 else 0) := by
  have e := congrArg (List.countP test) (List.dropLast_concat_getLast hr)
  simpa [List.getLast?_eq_some_getLast hr] using e.symm

/-- A charge on a processed vertex requires its successor to earn one credit.
The final vertex has yet to be processed. -/
lemma account_build {n : ℕ} (charges credits : ℕ → Bool)
    (allowed : List ℕ → Prop)
    (inherit : ∀ r z, allowed (r++[z]) → allowed r)
    (spend : ∀ r z, r ≠ [] → next n r = some z → allowed (r++[z]) →
        charges r.getLast! → credits z)
    (fuel : ℕ) (r : List ℕ) (hr : r ≠ [])
    (start : r.dropLast.countP charges ≤ r.countP credits)
    (keep : allowed (build n fuel r)) :
    (build n fuel r).dropLast.countP charges ≤ (build n fuel r).countP credits := by
  induction fuel generalizing r with
  | zero => exact start
  | succ fuel ih =>
    simp only [build] at keep ⊢
    cases e : next n r with
    | none => exact start
    | some z =>
      rw [e] at keep
      change allowed (build n fuel (r++[z])) at keep
      have now : allowed (r++[z]) := by
        suffices always : ∀ f a, allowed (build n f a) → allowed a from always _ _ keep
        intro f
        induction f with
        | zero => exact fun _ h => h
        | succ f back =>
          intro a ha
          simp only [build] at ha
          cases ee : next n a with
          | none => simpa [ee] using ha
          | some t => exact inherit a t (back (a++[t]) (by simpa [ee] using ha))
      apply ih _ (by simp) _ keep
      have charges_eq := count_decompose charges hr
      have pay := spend r z hr e now
      simp only [List.dropLast_concat,List.countP_append,List.countP_singleton]
      split_ifs at * <;> simp_all; omega

lemma row_nodup (n : ℕ) : (row n).Nodup := by
  suffices go : ∀ f r, r.Nodup → (build n f r).Nodup from go n [n] (by simp)
  intro f
  induction f with
  | zero => exact fun _ h => h
  | succ f ih =>
    intro r hr
    simp only [build]
    cases h : next n r with
    | none => exact hr
    | some z =>
      apply ih
      simp [List.nodup_append,hr]
      exact fun a ha e => (legal_next h).2.2.1 (e ▸ ha)

/-- A visited neighbor of any missed value must have had a distinct, larger
successor of matching parity. This applies simultaneously to a whole set of
missed values of one parity. -/
theorem missing_set_capacity {n b c : ℕ} (hn : 1 ≤ n) (s : Finset ℕ)
    (bounds : ∀ u ∈ s, 1 ≤ u ∧ b ≤ u ∧ u < n ∧ u%2=c)
    (miss : ∀ u ∈ s, u ∉ row n) :
    ((row n).filter (fun v => decide (∃ u ∈ s, (u+v).Prime))).length ≤
      (((row n).filter (fun z => decide (b < z ∧ z < n ∧ z%2=c))).length) := by
  let charges := fun v : ℕ => decide (∃ u ∈ s, (u+v).Prime)
  let credits := fun z : ℕ => decide (b < z ∧ z < n ∧ z%2=c)
  let allowed := fun r : List ℕ => (∀ u ∈ s, u ∉ r) ∧ (∀ x ∈ r, 1 ≤ x)
  have keep : allowed (row n) := by
    refine ⟨miss,?_⟩
    intro x hx
    exact (build_bounds (n:=n) (f:=n) (r:=[n]) (by simpa using hn) x hx).1
  have spend : ∀ r z, r ≠ [] → next n r = some z → allowed (r++[z]) →
      charges r.getLast! → credits z := by
    intro r z hr wz hsafe charge
    change decide (∃ u ∈ s, (u+r.getLast!).Prime) = true at charge
    obtain ⟨u,um,hprime⟩ := of_decide_eq_true charge
    obtain ⟨hu,hbu,hun,hpar⟩ := bounds u um
    have avoid := hsafe.1 u um
    have old : u ∉ r := fun m => avoid (List.mem_append_left _ m)
    obtain ⟨t,ht,lo⟩ := next_ge_candidate hu hun old hprime
    have et : t=z := Option.some.inj (ht.symm.trans wz)
    subst t
    have une : u≠z := fun e => avoid (by simp [e])
    obtain ⟨hzn,hz,hfresh,hzp⟩ := legal_next wz
    have wmem := mem_last_of_ne_nil hr
    have dl : r.getLast! ≠ u := fun e => old (e ▸ wmem)
    have dz : r.getLast! ≠ z := fun e => hfresh (e ▸ wmem)
    have odd1 := hprime.eq_two_or_odd
    have odd2 := hzp.eq_two_or_odd
    change decide _ = true
    apply decide_eq_true
    have pos := hsafe.2 _ (List.mem_append_left _ wmem)
    omega
  have inherit : ∀ r z, allowed (r++[z]) → allowed r := by
    intro r z safe
    exact ⟨fun u hu m => safe.1 u hu (List.mem_append_left _ m),
      fun x hx => safe.2 x (List.mem_append_left _ hx)⟩
  have account := account_build (n:=n) charges credits allowed inherit spend n [n]
    (by simp) (by simp) keep
  change (row n).dropLast.countP charges ≤ (row n).countP credits at account
  have rn : row n ≠ [] := List.ne_nil_of_mem (mem_build (n:=n) (f:=n) (r:=[n]) (x:=n) (by simp))
  have free : charges (row n).getLast! = false := by
    apply Bool.eq_false_iff.mpr
    intro hp
    obtain ⟨u,um,hp⟩ := of_decide_eq_true hp
    obtain ⟨z,step,_⟩ := next_ge_candidate (bounds u um).1 (bounds u um).2.2.1 (miss u um) hp
    rw [row_stopped] at step
    contradiction
  have decomp := count_decompose charges rn
  simp only [free,Bool.false_eq_true,if_false,Nat.add_zero] at decomp
  change ((row n).filter charges).length ≤ ((row n).filter credits).length
  rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
  omega

end RocheRestart

namespace RocheRestart
open OMA.S_oeis_a088643 (row)

/-- If y is the least missed value, every prime strictly between y and 2y
demands a different successor above y of the same parity as y. -/
theorem least_hole_capacity {n y : ℕ} (hy : 1 ≤ y) (hyn : y < n)
    (miss : y ∉ row n) (below : ∀ x, 1 ≤ x → x < y → x ∈ row n) :
    ((Finset.Ioo y (2*y)).filter Nat.Prime).card ≤ (n-1-y)/2 := by
  let neighbors := (row n).filter fun v => decide ((y+v).Prime)
  let higher := (row n).filter fun z => decide (y < z ∧ z < n ∧ z%2=y%2)
  have hcap : neighbors.length ≤ higher.length := by
    have := missing_set_capacity (n:=n) (b:=y) (c:=y%2) (by omega) {y}
      (by intro u hu; simp only [Finset.mem_singleton] at hu; subst u; exact ⟨hy,le_rfl,hyn,rfl⟩)
      (by simpa using miss)
    simpa [neighbors,higher] using this
  have demand : ((Finset.Ioo y (2*y)).filter Nat.Prime).card ≤ neighbors.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ => p-y)
    · intro p hp
      simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_Ioo] at hp
      simp only [Finset.mem_coe,List.mem_toFinset,neighbors,List.mem_filter,decide_eq_true_eq]
      exact ⟨below _ (by omega) (by omega),by simpa only [show y+(p-y)=p by omega] using hp.2⟩
    · intro p hp q hq eq
      simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_Ioo] at hp hq
      dsimp at eq
      omega
  have supply : higher.toFinset.card ≤ (Finset.Icc 1 ((n-1-y)/2)).card := by
    apply Finset.card_le_card_of_injOn (fun z : ℕ => (z-y)/2)
    · intro z hz
      simp only [Finset.mem_coe,List.mem_toFinset,higher,List.mem_filter,decide_eq_true_eq] at hz
      apply Finset.mem_Icc.mpr
      change 1 ≤ (z-y)/2 ∧ (z-y)/2 ≤ (n-1-y)/2
      obtain ⟨_,hlo,hhi,par⟩ := hz
      constructor
      · have : 2 ≤ z-y := by omega
        omega
      · exact Nat.div_le_div_right (by omega)

    · intro u hu v hv eq
      simp only [Finset.mem_coe,List.mem_toFinset,higher,List.mem_filter,decide_eq_true_eq] at hu hv
      dsimp at eq
      omega
  have exactSupply : higher.toFinset.card = higher.length :=
    List.toFinset_card_of_nodup ((row_nodup n).filter _)
  rw [exactSupply, Nat.card_Icc] at supply
  exact demand.trans (neighbors.toFinset_card_le.trans (hcap.trans (by omega)))

/-- All locally prime steps, terminality, and favoring each chosen entry over
every ultimately missed alternative still allow a premature stop. -/
def dominatesMissed (missing : List ℕ) : List ℕ → Bool
  | [] => true
  | [x] => missing.all fun y => !decide ((x+y).Prime)
  | x :: z :: rest =>
    decide ((x+z).Prime) &&
    (missing.all fun y => decide (¬ (x+y).Prime ∨ y < z)) &&
    dominatesMissed missing (z::rest)

example : dominatesMissed [1] [14,9,10,13,6,11,12,7,4,3,2,5,8] = true := by decide
example : row 14 = [14,9,10,13,6,11,12,7,4,3,8,5,2,1] := by decide

#print axioms missing_set_capacity
#print axioms least_hole_capacity
end RocheRestart

namespace RocheRestart
open Nat Finset

/-- Refinement of Mathlib's Bertrand estimate. Small primes use slots 2
through sqrt(2n), leaving slot 1 for one possible prime greater than n. -/
private theorem binom_bound_one (n w : ℕ) (hn : 512 ≤ n)
    (only : ∀ a : ℕ, a.Prime → n < a → a ≤ 2*n → a=w) :
    n.centralBinom ≤ (2*n) ^ (2*n).sqrt * 4^(2*n/3) := by
  let S := (range (2*n+1)).filter Nat.Prime
  let f := fun p => p ^ n.centralBinom.factorization p
  let exceptional := fun p => p ≤ (2*n).sqrt ∨ n<p
  have prod : n.centralBinom = ∏ p ∈ S, f p := by
    rw [← Nat.prod_pow_factorization_centralBinom]
    symm
    apply Finset.prod_filter_of_ne
    intro p _ h
    by_contra bad
    exact h (by simp [f, Nat.factorization_eq_zero_of_not_prime _ bad])
  have sz : (S.filter exceptional).card ≤ (2*n).sqrt := by
    have root : 1 ≤ (2*n).sqrt := by
      apply Nat.le_sqrt.mpr
      omega
    have upper : (S.filter exceptional).card ≤ (Icc 1 (2*n).sqrt).card := by
      apply card_le_card_of_injOn (fun a => if a ≤ (2*n).sqrt then a else 1)
      · intro a ha
        simp only [mem_coe,mem_filter,mem_range,S] at ha
        dsimp only
        split_ifs with h
        · exact mem_Icc.mpr ⟨ha.1.2.one_lt.le,h⟩
        · exact mem_Icc.mpr ⟨le_rfl,root⟩
      · intro a ha b hb eq
        simp only [mem_coe,mem_filter,mem_range,S,exceptional] at ha hb
        have ap := ha.1.2.one_lt
        have bp := hb.1.2.one_lt
        dsimp only at eq
        split_ifs at eq with x y z
        · exact eq
        · omega
        · omega
        · have aa := only a ha.1.2 (by tauto) (by omega)
          have bb := only b hb.1.2 (by tauto) (by omega)
          omega
    simpa using upper
  rw [prod, ← Finset.prod_filter_mul_prod_filter_not S exceptional f]
  apply mul_le_mul'
  · calc
      _ ≤ ∏ _p ∈ S.filter exceptional, 2*n := by
        apply Finset.prod_le_prod'
        intro p _
        exact Nat.pow_factorization_choose_le (by omega)
      _ ≤ _ := by simpa using (pow_right_mono₀ (a:=2*n) (by omega) sz)
  · have keep : (∏ p ∈ S.filter (fun a => ¬exceptional a), f p) =
        ∏ p ∈ (S.filter (fun a => ¬exceptional a)).filter (fun p => p ≤ 2*n/3), f p := by
      symm
      apply Finset.prod_filter_of_ne
      intro p hm hf
      simp only [mem_filter,mem_range,S,exceptional,not_or] at hm
      by_contra! large
      exact hf (by simp [f,Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
        (n:=n) (p:=p) (by omega) (by omega) (by omega)])
    rw [keep]
    calc
      _ ≤ ∏ p ∈ (S.filter (fun a => ¬exceptional a)).filter (fun p => p ≤ 2*n/3), p := by
        apply Finset.prod_le_prod'
        intro p hp
        simp only [mem_filter,mem_range,S,exceptional,not_or] at hp
        apply le_trans (pow_right_mono₀ hp.1.1.2.one_lt.le ?_) (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (by omega))
      _ ≤ primorial (2*n/3) := by
        apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro p hp
          simp only [mem_filter,mem_range,S] at hp ⊢
          exact ⟨by omega,hp.1.1.2⟩
        · intro p hp _
          exact (Finset.mem_filter.mp hp).2.one_lt.le
      _ ≤ _ := primorial_le_four_pow _

/-- There are two distinct primes in [n,2n) for every n at least three. -/
theorem two_primes_in_double (n : ℕ) (hn : 3 ≤ n) :
    ∃ q p : ℕ, n ≤ q ∧ q < p ∧ p < 2*n ∧ q.Prime ∧ p.Prime := by
  by_cases big : 512 ≤ n
  · obtain ⟨w,hw,hnw,hwmax⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    have wo := hw.eq_two_or_odd
    have wlt : w < 2*n := by omega
    by_contra nope
    have only : ∀ a : ℕ, a.Prime → n<a → a≤2*n → a=w := by
      intro a ha lo hi
      have ao := ha.eq_two_or_odd
      have alt : a<2*n := by omega
      rcases lt_trichotomy a w with lt | eq | gt
      · exact (nope ⟨a,w,by omega,lt,wlt,ha,hw⟩).elim
      · exact eq
      · exact (nope ⟨w,a,by omega,gt,alt,hw,ha⟩).elim
    have upper := binom_bound_one n w big only
    have powBound := bertrand_main_inequality big
    have lower := Nat.four_pow_lt_mul_centralBinom n (by omega)
    have contra := Nat.mul_le_mul_left n upper
    rw [← Nat.mul_assoc] at contra
    omega
  by_cases h3 : n ≤ 3
  · exact ⟨3,5,h3,by decide,by omega,by norm_num1,by norm_num1⟩
  by_cases h5 : n ≤ 5
  · exact ⟨5,7,h5,by decide,by omega,by norm_num1,by norm_num1⟩
  by_cases h7 : n ≤ 7
  · exact ⟨7,11,h7,by decide,by omega,by norm_num1,by norm_num1⟩
  by_cases h11 : n ≤ 11
  · exact ⟨11,13,h11,by decide,by omega,by norm_num1,by norm_num1⟩
  by_cases h19 : n ≤ 19
  · exact ⟨19,23,h19,by decide,by omega,by norm_num1,by norm_num1⟩
  by_cases h31 : n ≤ 31
  · exact ⟨31,37,h31,by decide,by omega,by norm_num1,by norm_num1⟩
  by_cases h59 : n ≤ 59
  · exact ⟨59,61,h59,by decide,by omega,by norm_num1,by norm_num1⟩
  by_cases h109 : n ≤ 109
  · exact ⟨109,113,h109,by decide,by omega,by norm_num1,by norm_num1⟩
  by_cases h199 : n ≤ 199
  · exact ⟨199,211,h199,by decide,by omega,by norm_num1,by norm_num1⟩
  by_cases h389 : n ≤ 389
  · exact ⟨389,397,h389,by decide,by omega,by norm_num1,by norm_num1⟩
  by_cases h769 : n ≤ 769
  · exact ⟨769,773,h769,by decide,by omega,by norm_num1,by norm_num1⟩

  omega

#print axioms two_primes_in_double
end RocheRestart

namespace RocheRestart
open OMA.S_oeis_a088643 (row next build)

/-- The two largest prime sums force a zigzag with arbitrary even stride.
After i pairs, the old entries are precisely the first i members of each
progression. No assumption about smaller primes is used. -/
theorem arbitrary_opening (n L g : ℕ) (hL : 1 ≤ L) (hLn : L < n)
    (hg : 0 < g) (ge : g%2=0)
    (hp : (n+L).Prime) (hq : (n+L-g).Prime)
    (cap : ∀ q : ℕ, q.Prime → q < 2*n → q ≤ n+L-g ∨ q=n+L)
    (i : ℕ) (apos : g*i < n) (binside : ∀ j < i, L+g*j<n) :
    ∃ pre : List ℕ, build n (2*i) [n] = pre ++ [n-g*i] ∧
      ∀ z, z ∈ pre ↔ ∃ j < i, z=n-g*j ∨ z=L+g*j := by
  have odd : (n+L)%2=1 := hp.eq_two_or_odd.resolve_left (by omega)
  have ev : ∀ j, (g*j)%2=0 := fun j => by rw [Nat.mul_mod,ge]; simp
  induction i with
  | zero => exact ⟨[],by simp [build],by simp⟩
  | succ i ih =>
    have mul : g*(i+1)=g*i+g := by rw [Nat.mul_succ]
    rw [mul] at apos
    obtain ⟨pre,hpre,hmem⟩ := ih (by omega) (fun j hj => binside j (by omega))
    have ib := binside i (by omega)
    have ei := ev i
    have ei' := ev (i+1)
    rw [mul] at ei'
    have first : next n (pre++[n-g*i]) = some (L+g*i) := by
      apply next_of_largest (by omega) ib
      · simp only [List.mem_append,List.mem_singleton,hmem,not_or]
        constructor
        · rintro ⟨j,hj,e | e⟩ <;> have ej := ev j <;>
            have mono := Nat.mul_lt_mul_of_pos_left hj hg <;> omega
        · omega
      · simpa [show L+g*i+(n-g*i)=n+L by omega] using hp
      · intro z hz hzn hzprime
        simp at hzprime
        have := cap _ hzprime (by omega)
        omega
    have second : next n ((pre++[n-g*i])++[L+g*i]) = some (n-g*(i+1)) := by
      apply next_of_largest (by omega) (by omega)
      · simp only [List.mem_append,List.mem_singleton,hmem,not_or]
        refine ⟨⟨?_,?_⟩,?_⟩
        · rintro ⟨j,hj,e | e⟩ <;> have ej := ev j <;>
            have mono := Nat.mul_lt_mul_of_pos_left hj hg <;> omega
        · omega
        · omega
      · simpa [show n-g*(i+1)+(L+g*i)=n+L-g by omega] using hq
      · intro z hz hzn hzprime
        simp at hzprime
        have := cap _ hzprime (by omega)
        have eq : z=n-g*i := by omega
        simp [eq]
    refine ⟨(pre++[n-g*i])++[L+g*i],?_,?_⟩
    · rw [show 2*(i+1)=2*i+2 by omega,build_add,hpre]
      simp only [build,first,second]
    · intro z
      simp only [List.mem_append,List.mem_singleton,hmem]
      constructor
      · rintro ((⟨j,hj,e⟩ | e) | e)
        · exact ⟨j,by omega,e⟩
        · exact ⟨i,by omega,Or.inl e⟩
        · exact ⟨i,by omega,Or.inr e⟩
      · rintro ⟨j,hj,e⟩
        rcases Nat.lt_or_ge j i with lt | ge'
        · exact Or.inl (Or.inl ⟨j,lt,e⟩)
        · have : j=i := by omega
          subst j
          tauto

/-- The first entry below the top matching band is explicit.
The assumption g ≤ L says that the second largest prime is at least n. -/
theorem first_exit (n L g : ℕ) (hL : 1 ≤ L) (hLn : L < n)
    (hg : 0 < g) (ge : g%2=0) (short : g ≤ L)
    (hp : (n+L).Prime) (hq : (n+L-g).Prime)
    (cap : ∀ q : ℕ, q.Prime → q < 2*n → q ≤ n+L-g ∨ q=n+L) :
    let i := (n-L)/g+1
    ∃ pre : List ℕ, build n (2*i) [n] = pre ++ [n-g*i] ∧
      (∀ z, z ∈ pre ↔ ∃ j < i, z=n-g*j ∨ z=L+g*j) ∧
      (∀ z ∈ pre, L ≤ z ∧ z ≤ n) ∧ 1 ≤ n-g*i ∧ n-g*i < L := by
  let t := (n-L)/g
  have val : (n-L)%g+g*t=n-L := Nat.mod_add_div _ _
  have small := Nat.mod_lt (n-L) hg
  have odd := hp.eq_two_or_odd.resolve_left (by omega : n+L ≠ 2)
  have even : (g*t)%2=0 := by rw [Nat.mul_mod,ge]; simp
  have strict : g*t < n-L := by omega
  have final : g*(t+1) = g*t+g := Nat.mul_succ _ _
  have inside : ∀ j, j<t+1 → L+g*j<n := by
    intro j hj
    have le := Nat.mul_le_mul_left g (show j≤t by omega)
    omega
  obtain ⟨pre,hr,hmem⟩ := arbitrary_opening n L g hL hLn hg ge hp hq cap
    (t+1) (by omega) inside
  have stopPos : 1 ≤ n-g*(t+1) := by omega
  have stopLow : n-g*(t+1) < L := by omega
  refine ⟨pre,hr,hmem,?_,stopPos,stopLow⟩
  intro z hz
  obtain ⟨j,hj,e | e⟩ := (hmem z).mp hz <;> have b := inside j hj <;> omega

#print axioms arbitrary_opening
#print axioms first_exit
/-- At the first exit, the used upper entries comprise exactly two residue
classes modulo the gap. This gives the initial state of the remaining walk
without computing the ordering of the opening. -/
theorem exit_residues (n L g : ℕ) (hL : 1 ≤ L) (hLn : L < n)
    (hg : 0 < g) (ge : g%2=0) (short : g ≤ L)
    (hp : (n+L).Prime) (hq : (n+L-g).Prime)
    (cap : ∀ q : ℕ, q.Prime → q < 2*n → q ≤ n+L-g ∨ q=n+L) :
    let i := (n-L)/g+1
    ∃ pre : List ℕ, build n (2*i) [n] = pre ++ [n-g*i] ∧
      1 ≤ n-g*i ∧ n-g*i < L ∧
      ∀ z, z ∈ pre ↔ L ≤ z ∧ z ≤ n ∧ (z%g=n%g ∨ z%g=L%g) := by
  obtain ⟨pre,hr,hmem,hinterval,hlo,hhi⟩ := first_exit n L g hL hLn hg ge short hp hq cap
  refine ⟨pre,hr,hlo,hhi,?_⟩
  intro z
  constructor
  · intro mem
    obtain ⟨low,high⟩ := hinterval z mem
    refine ⟨low,high,?_⟩
    obtain ⟨j,hj,e | e⟩ := (hmem z).mp mem
    · left
      change z ≡ n [MOD g]
      apply (Nat.modEq_iff_dvd' high).mpr
      exact ⟨j,by omega⟩
    · right
      change z ≡ L [MOD g]
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' low).mpr
      exact ⟨j,by omega⟩
  · rintro ⟨low,high,e | e⟩
    · have div := (Nat.modEq_iff_dvd' high).mp e
      have bound := Nat.div_le_div_right (c:=g) (show n-z ≤ n-L by omega)
      have exactMul := Nat.mul_div_cancel' div
      exact (hmem z).mpr ⟨(n-z)/g,by omega,Or.inl (by omega)⟩
    · have div := (Nat.modEq_iff_dvd' low).mp (Eq.symm e)
      have bound := Nat.div_le_div_right (c:=g) (show z-L ≤ n-L by omega)
      have exactMul := Nat.mul_div_cancel' div
      exact (hmem z).mpr ⟨(z-L)/g,by omega,Or.inr (by omega)⟩

#print axioms exit_residues

end RocheRestart

namespace RocheRestart
open OMA.S_oeis_a088643 (next build row)

def secondPrime (n : ℕ) : ℕ := Nat.findGreatest Nat.Prime (topPrime n-1)

theorem largest_two_spec (n : ℕ) (hn : 3 ≤ n) :
    n ≤ secondPrime n ∧ secondPrime n < topPrime n ∧
    (secondPrime n).Prime ∧ (topPrime n).Prime ∧ topPrime n < 2*n ∧
    ∀ a : ℕ, a.Prime → a < 2*n → a ≤ secondPrime n ∨ a=topPrime n := by
  obtain ⟨a,b,na,ab,bn,ap,bp⟩ := two_primes_in_double n hn
  obtain ⟨np,pu,prime,pcap⟩ := topPrime_spec n (by omega)
  have high := pcap b bp bn
  have wa : a ≤ topPrime n - 1 := by omega
  have qlo : a ≤ secondPrime n := Nat.le_findGreatest wa ap
  have qhi := Nat.findGreatest_le (P:=Nat.Prime) (topPrime n-1)
  refine ⟨by omega,by unfold secondPrime; omega, Nat.findGreatest_spec wa ap,prime,pu,?_⟩
  intro z hz hb
  have := pcap z hz hb
  by_cases e : z=topPrime n
  · exact Or.inr e
  · exact Or.inl (Nat.le_findGreatest (by omega) hz)

/-- For every start, compute the exact first excursion from the two largest
eligible primes. The lower endpoint of the upper band is L = p−n. -/
theorem actual_opening (n : ℕ) (hn : 3 ≤ n) :
    let L := topPrime n-n
    let g := topPrime n-secondPrime n
    let i := (n-L)/g+1
    ∃ pre : List ℕ, build n (2*i) [n] = pre ++ [n-g*i] ∧
      2*i ≤ n ∧ 1 ≤ n-g*i ∧ n-g*i < L ∧
      (∀ z, z ∈ pre ↔ L ≤ z ∧ z ≤ n ∧ (z%g=n%g ∨ z%g=L%g)) := by
  let p := topPrime n
  let q := secondPrime n
  let L := p-n
  let g := p-q
  let i := (n-L)/g+1
  obtain ⟨nq,qp,hq,hp,pu,cap⟩ := largest_two_spec n hn
  change n ≤ q at nq
  change q<p at qp
  change p<2*n at pu
  have ohp := hp.eq_two_or_odd
  have ohq := hq.eq_two_or_odd
  change p=2 ∨ p%2=1 at ohp
  change q=2 ∨ q%2=1 at ohq
  have ge : g%2=0 := by dsimp [g]; omega
  have gp : 2≤g := by dsimp [g] at *; omega
  have eqp : n+L=p := by dsimp [L]; omega
  have eqq : n+L-g=q := by dsimp [L,g]; omega
  obtain ⟨pre,hr,lo,hi,mem⟩ :=
    exit_residues n L g (by dsimp [L]; omega) (by dsimp [L]; omega) (by omega) ge
      (by dsimp [L,g]; omega) (eqp ▸ hp) (eqq ▸ hq)
      (fun z hz hu => by simpa only [eqp,eqq,show p-(p-q)=q by omega,g] using cap z hz hu)
  change 1 ≤ n-g*i at lo
  have size := Nat.mul_le_mul_right i gp
  exact ⟨pre,hr,by change 2*i ≤ n; omega,lo,hi,mem⟩

/-- Future coverage depends only on the current entry and the set already used. -/
lemma build_same_set (n f : ℕ) (r t : List ℕ) (sets : r.toFinset=t.toFinset)
    (last : r.getLast!=t.getLast!) :
    (build n f r).toFinset=(build n f t).toFinset := by
  induction f generalizing r t with
  | zero => exact sets
  | succ f ih =>
    have mem : ∀ u, u ∈ r ↔ u ∈ t := fun u => by
      simpa using (show u ∈ r.toFinset ↔ u ∈ t.toFinset by rw [sets])
    have nxe : next n r = next n t := by
      unfold next
      rw [last]
      apply congrArg List.head?
      apply List.filter_congr
      intro u _
      simp only [mem]
    simp only [build,nxe]
    cases h : next n t with
    | none => exact sets
    | some z => exact ih _ _ (by simp [List.toFinset_append,sets]) (by simp)

/-- The opening can be replaced by a sorted list of the two residue classes.
The resulting state is generally not an ordinary smaller row. -/
def resumeAfterOpening (n : ℕ) : List ℕ :=
  let L := topPrime n-n
  let g := topPrime n-secondPrime n
  let i := (n-L)/g+1
  let used := (List.range (n+1)).filter fun z => decide (L≤z ∧ (z%g=n%g ∨ z%g=L%g))
  build n (n-2*i) (used ++ [n-g*i])

theorem coverage_after_opening (n : ℕ) (hn : 3 ≤ n) :
    (row n).toFinset = (resumeAfterOpening n).toFinset := by
  let L := topPrime n-n
  let g := topPrime n-secondPrime n
  let i := (n-L)/g+1
  let used := (List.range (n+1)).filter fun z => decide (L≤z ∧ (z%g=n%g ∨ z%g=L%g))
  obtain ⟨pre,hr,size,lo,hi,mem⟩ := actual_opening n hn
  have sets : pre.toFinset=used.toFinset := by
    ext z
    simp only [List.mem_toFinset,used,List.mem_filter,List.mem_range,decide_eq_true_eq,mem]
    dsimp [L,g]
    omega
  have first : build n (2*i) [n] = pre++[n-g*i] := hr
  have take : 2*i ≤ n := size
  change (build n n [n]).toFinset = (build n (n-2*i) (used++[n-g*i])).toFinset
  calc
    _ = (build n (2*i+(n-2*i)) [n]).toFinset := by rw [Nat.add_sub_of_le take]
    _ = _ := by
      rw [build_add,first]
      exact build_same_set _ _ _ _ (by simp [List.toFinset_append,sets]) (by simp)

theorem original_iff_after_opening :
    (type_of% @OMA.S_oeis_a088643.main) ↔
    (∀ n : ℕ, 3 ≤ n → (resumeAfterOpening n).toFinset = Finset.Icc 1 n) := by
  constructor
  · intro all n hn
    rw [← coverage_after_opening n hn]
    exact all n (by omega)
  · intro all n hn
    by_cases large : 3≤n
    · rw [coverage_after_opening n large]
      exact all n large
    interval_cases n <;> decide

#print axioms actual_opening
#print axioms original_iff_after_opening
end RocheRestart

namespace RocheRestart
open OMA.S_oeis_a088643 (next build row)

/-- If all entries below m are fresh, every prime in (last,last+m) supplies a move. -/
theorem fresh_interval_step {n m : ℕ} {r : List ℕ} (hm : m ≤ n)
    (fresh : ∀ u, 1 ≤ u → u < m → u ∉ r) {p : ℕ}
    (prime : p.Prime) (lo : r.getLast! < p) (hi : p < r.getLast! + m) :
    ∃ z, next n r = some z ∧ p-r.getLast! ≤ z := by
  apply next_ge_candidate (by omega) (by omega) (fresh _ (by omega) (by omega))
  rwa [show p-r.getLast!+r.getLast!=p by omega]

/-- A newly visited strict low point above 1 can always continue. -/
theorem record_low_step {n x : ℕ} {r : List ℕ} (hx : 2 ≤ x) (hn : x ≤ n)
    (fresh : ∀ u, 1 ≤ u → u < x → u ∉ r) (last : r.getLast! = x) :
    ∃ z, next n r = some z := by
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
  have odd := hp.eq_two_or_odd
  have below : p < 2*x := by omega
  obtain ⟨z,hz,_⟩ := fresh_interval_step hn fresh hp (by omega) (by omega)
  exact ⟨z,hz⟩

/-- At a terminal row the first prime above its last entry yields an actual
visited value no greater than the distance to that prime, whenever that
distance is below n. In particular every prime in (last,last+n) gives a
visited value. -/
theorem terminal_prime_witness {n p : ℕ} (hp : p.Prime)
    (lo : (row n).getLast! < p) (hi : p < (row n).getLast! + n) :
    p-(row n).getLast! ∈ row n := by
  by_contra missing
  have prime : (p-(row n).getLast!+(row n).getLast!).Prime := by
    simpa only [Nat.sub_add_cancel (Nat.le_of_lt lo)] using hp
  obtain ⟨z,hz,_⟩ := next_ge_candidate (n:=n) (u:=p-(row n).getLast!) (by omega) (by omega) missing prime
  rw [row_stopped] at hz
  contradiction

/-- At the first exit the row either already covers its interval or has
a legal next move. This includes the boundary exit at 1. -/
theorem first_exit_never_strands (n : ℕ) (hn : 3 ≤ n) :
    let L := topPrime n-n
    let g := topPrime n-secondPrime n
    let i := (n-L)/g+1
    let r := build n (2*i) [n]
    r.toFinset = Finset.Icc 1 n ∨ ∃ z, next n r = some z := by
  let L := topPrime n-n
  let g := topPrime n-secondPrime n
  let i := (n-L)/g+1
  let x := n-g*i
  obtain ⟨pre,hr,size,lo,hi,mem⟩ := actual_opening n hn
  change build n (2*i) [n] = pre++[x] at hr
  change 1 ≤ x at lo
  change x < L at hi
  change (build n (2*i) [n]).toFinset = _ ∨ ∃ z, next n (build n (2*i) [n]) = some z
  rw [hr]
  have fresh : ∀ u, 1 ≤ u → u<x → u ∉ pre++[x] := by
    intro u hu hux
    simp only [List.mem_append,List.mem_singleton,mem,not_or]
    change ¬(L≤u ∧ _) ∧ u≠x
    constructor
    · intro h; omega
    · omega
  by_cases two : 2 ≤ x
  · exact Or.inr (record_low_step two (by dsimp [x]; omega) fresh (by simp))
  have xe : x=1 := by omega
  by_cases room : 2<L
  · right
    have unused : 2 ∉ pre++[x] := by
      simp only [List.mem_append,List.mem_singleton,mem,not_or]
      change ¬(L≤2 ∧ _) ∧ 2≠x
      exact ⟨fun h => (by omega),by omega⟩
    obtain ⟨z,h,_⟩ := next_ge_candidate (n:=n) (r:=pre++[x]) (u:=2)
      (by decide) (by omega) unused (by simp [xe]; decide)
    exact ⟨z,h⟩
  · left
    obtain ⟨nq,qp,hq,hp,pu,_⟩ := largest_two_spec n hn
    have leq : g≤L := by dsimp [g,L]; omega
    have oddp := hp.eq_two_or_odd
    have oddq := hq.eq_two_or_odd
    change topPrime n=2 ∨ topPrime n%2=1 at oddp
    change secondPrime n=2 ∨ secondPrime n%2=1 at oddq
    have gg : g=2 := by dsimp [g] at *; omega
    have ll : L=2 := by omega
    have oddn : n%2=1 := by dsimp [L] at ll; omega
    ext z
    simp only [List.mem_toFinset,List.mem_append,List.mem_singleton,Finset.mem_Icc,mem]
    change (L≤z ∧ z≤n ∧ (z%g=n%g ∨ z%g=L%g)) ∨ z=x ↔ 1≤z ∧ z≤n
    rw [gg,ll,oddn,xe]
    omega

#print axioms terminal_prime_witness
#print axioms first_exit_never_strands
end RocheRestart

namespace RocheRestart
open OMA.S_oeis_a088643 (next build row)

lemma extend_eq_append (n f : ℕ) (r : List ℕ) : ∃ t, build n f r = r++t := by
  induction f generalizing r with
  | zero => exact ⟨[], by simp [build]⟩
  | succ f ih =>
    simp only [build]
    cases h : next n r with
    | none => exact ⟨[],by simp⟩
    | some z =>
      obtain ⟨t,eq⟩ := ih (r++[z])
      exact ⟨z::t,by simpa using eq⟩

/-- While y waits to be chosen, each processed neighbor spends a distinct
slot of its parity at least y. Counts here begin at any actual prefix. -/
theorem endpoint_account {n y : ℕ} (hy : 1 ≤ y) (hyn : y < n)
    (f : ℕ) (r : List ℕ) (hne : r≠[]) (positive : ∀ v ∈ r, 1 ≤ v)
    (waits : y ∉ (build n f r).dropLast) :
    let charge := fun v : ℕ => decide (v≠y ∧ (v+y).Prime)
    let credit := fun v : ℕ => decide (y≤v ∧ v<n ∧ v%2=y%2)
    (build n f r).dropLast.countP charge + r.countP credit ≤
      (build n f r).countP credit + r.dropLast.countP charge := by
  let charge := fun v : ℕ => decide (v≠y ∧ (v+y).Prime)
  let credit := fun v : ℕ => decide (y≤v ∧ v<n ∧ v%2=y%2)
  change (build n f r).dropLast.countP charge + r.countP credit ≤
      (build n f r).countP credit + r.dropLast.countP charge
  induction f generalizing r with
  | zero => simp [build,Nat.add_comm]
  | succ f ih =>
    simp only [build] at waits ⊢
    cases step : next n r with
    | none => simp [Nat.add_comm]
    | some z =>
      rw [step] at waits
      change y ∉ (build n f (r++[z])).dropLast at waits
      obtain ⟨hnz,hz,hfresh,hprime⟩ := legal_next step
      have later := ih (r++[z]) (by simp) (by intro w hw; rcases List.mem_append.mp hw with h | h; exact positive _ h; simpa using (show 1≤w by simpa [List.mem_singleton.mp h] using hz)) waits
      obtain ⟨extra,suffix⟩ := extend_eq_append n f (r++[z])
      have old : y ∉ r := by
        intro hyold
        apply waits
        rw [suffix,List.append_assoc]
        cases extra with
        | nil => simpa using hyold
        | cons a rest => simp [List.dropLast_append_of_ne_nil,hyold]
      have pay : charge r.getLast! → credit z := by
        intro hv
        obtain ⟨une,prime⟩ := of_decide_eq_true hv
        obtain ⟨a,ha,hle⟩ := next_ge_candidate hy hyn old (Nat.add_comm _ _ ▸ prime)
        have eq := Option.some.inj (ha.symm.trans step)
        have hpos := positive _ (mem_last_of_ne_nil hne)
        have ne : r.getLast! ≠ z := fun e => hfresh (e ▸ mem_last_of_ne_nil hne)
        have op := prime.eq_two_or_odd
        have oz := hprime.eq_two_or_odd
        change decide _ = true
        apply decide_eq_true
        omega
      have decomp := count_decompose charge hne
      simp only [List.dropLast_concat,List.countP_append,List.countP_singleton] at later
      split_ifs at later decomp <;> simp_all <;> omega

/-- If t is the actual endpoint, every distinct neighbor in [1,n] was processed
before t. Each used a separate vertex of t's parity between t and n-1. -/
theorem endpoint_neighbor_bound {n t : ℕ} (ht : 1≤t) (htn : t<n)
    (endpoint : (row n).getLast! = t) :
    ((Finset.Icc 1 n).filter (fun v => v≠t ∧ (v+t).Prime)).card ≤
    (n-1-t)/2+1 := by
  let charge := fun v : ℕ => decide (v≠t ∧ (v+t).Prime)
  let credit := fun v : ℕ => decide (t≤v ∧ v<n ∧ v%2=t%2)
  have rn : row n ≠ [] := List.ne_nil_of_mem (mem_build (n:=n) (f:=n) (r:=[n]) (x:=n) (by simp))
  have split := List.dropLast_concat_getLast rn
  have re : (row n).dropLast++[t]=row n := by
    have l : (row n).getLast rn=t := by simpa [List.getLast?_eq_some_getLast rn] using endpoint
    simpa [l] using split
  have no : t ∉ (row n).dropLast := by
    have h := row_nodup n
    rw [← re,List.nodup_append] at h
    exact fun m => h.2.2 t m t (by simp) rfl
  have al := endpoint_account ht htn n [n] (by simp) (by simp;omega) no
  change (row n).dropLast.countP charge + [n].countP credit ≤
    (row n).countP credit + [n].dropLast.countP charge at al
  have total : (row n).countP charge = (row n).dropLast.countP charge := by
    rw [count_decompose charge rn]
    simp only [endpoint,charge,ne_eq,not_true_eq_false,false_and,decide_false,Bool.false_eq_true,if_false,Nat.add_zero]
  have count : (row n).countP charge ≤ (row n).countP credit := by simpa [total,credit] using al
  have demand : ((Finset.Icc 1 n).filter (fun v => v≠t ∧ (v+t).Prime)) ⊆
      ((row n).filter charge).toFinset := by
    intro v hv
    obtain ⟨memI,une,prime⟩ := Finset.mem_filter.mp hv
    obtain ⟨pos,hi⟩ := Finset.mem_Icc.mp memI
    have mem : v ∈ row n := by
      by_cases e : v=n
      · subst v; exact mem_build (r:=[n]) (by simp)
      by_contra absent
      obtain ⟨z,hz,_⟩ := next_ge_candidate (n:=n) pos (by omega) absent (by rwa [endpoint])
      rw [row_stopped] at hz
      contradiction
    simp [charge,mem,une,prime]
  have need := (Finset.card_le_card demand).trans (List.toFinset_card_le _)
  have supply : ((row n).filter credit).toFinset.card ≤ (Finset.Icc 0 ((n-1-t)/2)).card := by
    apply Finset.card_le_card_of_injOn (fun v : ℕ => (v-t)/2)
    · intro v hv
      simp only [Finset.mem_coe,List.mem_toFinset,List.mem_filter,credit,decide_eq_true_eq] at hv
      apply Finset.mem_Icc.mpr
      exact ⟨Nat.zero_le _,Nat.div_le_div_right (by omega)⟩
    · intro v hv w hw eq
      simp only [Finset.mem_coe,List.mem_toFinset,List.mem_filter,credit,decide_eq_true_eq] at hv hw
      dsimp at eq
      omega
  rw [List.toFinset_card_of_nodup ((row_nodup n).filter _),Nat.card_Icc] at supply
  rw [← List.countP_eq_length_filter] at supply need
  omega

#print axioms endpoint_account
#print axioms endpoint_neighbor_bound
end RocheRestart

namespace RocheRestart
open OMA.S_oeis_a088643 (next build row)

def left (n : ℕ) (r : List ℕ) := Finset.Icc 1 n \ r.toFinset

lemma mem_left {v n : ℕ} {r : List ℕ} : v ∈ left n r ↔ 1 ≤ v ∧ v ≤ n ∧ v ∉ r := by
  simp [left,and_assoc]

lemma left_step (n z : ℕ) (r : List ℕ) : left n (r++[z]) = (left n r).erase z := by
  ext v
  simp [mem_left, and_comm, and_left_comm, and_assoc]

lemma choose_left {n : ℕ} {r : List ℕ} (root : n ∈ r) {v : ℕ}
    (mem : v ∈ left n r) (edge : (v+r.getLast!).Prime) :
    ∃ w, next n r = some w ∧ v ≤ w := by
  obtain ⟨pos,hi,free⟩ := mem_left.mp mem
  have ne : v≠n := fun e => free (e ▸ root)
  exact next_ge_candidate pos (by omega) free edge

/-- The remaining graph and current entry determine the choice across starts. -/
lemma next_same_left {n k : ℕ} {r s : List ℕ} (nr : n ∈ r) (ks : k ∈ s)
    (eq : left n r = left k s) (last : r.getLast! = s.getLast!) :
    next n r = next k s := by
  have bound : ∀ {a b : ℕ} {u t : List ℕ}, b ∈ t → left a u=left b t →
      u.getLast!=t.getLast! → ∀ {z}, next a u=some z → ∃ w, next b t=some w ∧ z≤w := by
    intro a b u t bt sets e z h
    obtain ⟨hi,lo,free,edge⟩ := legal_next h
    have mem : z∈left a u := mem_left.mpr ⟨lo,by omega,free⟩
    exact choose_left bt (sets ▸ mem) (e ▸ edge)
  cases h : next n r with
  | none =>
    cases j : next k s with
    | none => rfl
    | some w => obtain ⟨z,hz,_⟩ := bound nr eq.symm last.symm j; simp [h] at hz
  | some z =>
    obtain ⟨w,hw,le⟩ := bound ks eq last h
    obtain ⟨v,hv,le'⟩ := bound nr eq.symm last.symm hw
    have e := Option.some.inj (hv.symm.trans h)
    rw [hw,show z=w by omega]

theorem build_same_left {n k : ℕ} (f : ℕ) {r s : List ℕ} (nr : n ∈ r) (ks : k ∈ s)
    (eq : left n r = left k s) (last : r.getLast! = s.getLast!) :
    left n (build n f r) = left k (build k f s) := by
  induction f generalizing r s with
  | zero => exact eq
  | succ f ih =>
    simp only [build,next_same_left nr ks eq last]
    cases h : next k s with
    | none => exact eq
    | some z => exact ih (by simp [nr]) (by simp [ks]) (by simp [left_step,eq]) (by simp)

lemma prefix_contained (n f : ℕ) : ∀ x ∈ build n f [n], x ∈ row n := by
  intro x hx
  by_cases e : f≤n
  · have mem := mem_build (n:=n) (f:=n-f) hx
    rw [←build_add,Nat.add_sub_of_le e] at mem
    exact mem
  · have h : build n (f-n) (row n)=row n := by
      cases (f-n) <;> simp [build,row_stopped]
    change build n (f-n) (build n n [n])=row n at h
    rw [←build_add,show n+(f-n)=f by omega] at h
    rwa [←h]

def weight (v : ℕ) : ℤ := if v%2=0 then -1 else 1

lemma weight_range (k : ℕ) : ∑ v ∈ Finset.Icc 1 k, weight v = (k%2 : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ins : Finset.Icc 1 (k+1) = insert (k+1) (Finset.Icc 1 k) := by ext z; simp; omega
    rw [ins,Finset.sum_insert (by simp),ih]
    simp only [weight]
    split <;> omega

theorem balanced_prefix (n f : ℕ) (pos : 1≤n) :
    let r := build n f [n]
    ∑ v ∈ left n r, weight v = 1 - ((r.getLast!%2 : ℕ) : ℤ) := by
  suffices go : ∀ (j : ℕ) (r : List ℕ), r ≠ [] → (∀ v ∈ r, 1≤v) →
      (∑ v ∈ left n r,weight v) = 1-((r.getLast!%2 : ℕ) : ℤ) →
      (∑ v ∈ left n (build n j r),weight v) = 1-(((build n j r).getLast!%2 : ℕ) : ℤ) by
    apply go _ _ (by simp) (by simpa using pos)
    have l : left n [n] = Finset.Icc 1 (n-1) := by ext v; simp [mem_left]; omega
    rw [l,weight_range]
    simp; omega
  intro j
  induction j with
  | zero => exact fun _ _ _ a => a
  | succ j ih =>
    intro r ne positive inv
    simp only [build]
    cases h : next n r with
    | none => exact inv
    | some z =>
      obtain ⟨hi,hz,free,edge⟩ := legal_next h
      apply ih _ (by simp) (by intro u hu; rcases List.mem_append.mp hu with hw|hw; exact positive _ hw; simpa only [List.mem_singleton.mp hw] using hz)
      have zl : z ∈ left n r := mem_left.mpr ⟨hz,by omega,free⟩
      have sum := Finset.add_sum_erase (left n r) weight zl
      have p := positive _ (mem_last_of_ne_nil ne)
      have neq : z ≠ r.getLast! := fun e => free (e ▸ mem_last_of_ne_nil ne)
      have odd := edge.eq_two_or_odd
      rw [left_step,show (r++[z]).getLast!=z by simp]
      change weight z + (∑ v ∈ (left n r).erase z,weight v) = _ at sum
      simp only [weight] at sum inv ⊢
      split at sum <;> omega
end RocheRestart

namespace RocheRestart
open OMA.S_oeis_a088643 (next build row)

def gatePrefix (v : ℕ) (a b c d e : Bool) : List ℕ :=
  [31] ++ (if a then [26] else []) ++ (if b then [27] else []) ++ (if c then [28] else []) ++ (if d then [29] else []) ++ (if e then [30] else []) ++ [v]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gate_table : ∀ a b c d e : Bool, ∀ v : Fin 26, 1 ≤ v.val →
    let r := gatePrefix v a b c d e
    (∑ z ∈ left 31 r,weight z) = 1 - ((v.val%2 : ℕ) : ℤ) →
    left 31 (build 31 31 r) = ∅ := by
  intro a b c d e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

/-- Every first entry into 1,...,25 finishes the entire original row
provided no unused number at that moment exceeds 30. -/
theorem finish_below_twenty_five (n j : ℕ) (hn : 25≤n) :
    let r := build n j [n]
    let x := r.getLast!
    x≤25 → (∀ u, 1≤u → u≤25 → u≠x → u∉r) →
    (∀ u ∈ left n r, u≤30) → (row n).toFinset=Finset.Icc 1 n := by
  let r := build n j [n]
  let x := r.getLast!
  change x≤25 → (∀ u,1≤u → u≤25 → u≠x → u∉r) → (∀ u ∈ left n r,u≤30) → _
  intro low fresh cap
  change x≤25 at low
  change ∀ u, 1≤u → u≤25 → u≠x → u∉r at fresh
  change ∀ u ∈ left n r, u≤30 at cap
  have nr : n∈r := mem_build (r:=[n]) (by simp)
  have xr : x∈r := mem_last_of_ne_nil (List.ne_nil_of_mem nr)
  have xpos : 1≤x := (build_bounds (n:=n) (r:=[n]) (f:=j) (by simp;omega) x xr).1
  let a := decide (26 ∉ left n r)
  let b := decide (27 ∉ left n r)
  let c := decide (28 ∉ left n r)
  let d := decide (29 ∉ left n r)
  let e := decide (30 ∉ left n r)
  let s := gatePrefix x a b c d e
  have key : left n r = left 31 s := by
    have canon (u : ℕ) : u ∈ left 31 s ↔ 1≤u ∧ u≤31 ∧ u≠31 ∧
        (u≠26 ∨ a=false) ∧ (u≠27 ∨ b=false) ∧ (u≠28 ∨ c=false) ∧ (u≠29 ∨ d=false) ∧ (u≠30 ∨ e=false) ∧ u≠x := by
      rw [mem_left]
      dsimp only [s,gatePrefix]
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp
    ext u
    rw [canon]
    by_cases small : u≤25
    · rw [mem_left]
      constructor
      · rintro ⟨hp,_,un⟩
        have ne : u≠x := fun e => un (e ▸ xr)
        exact ⟨hp,by omega,by omega,Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),ne⟩
      · rintro ⟨hp,_,_,_,_,_,_,_,ne⟩
        exact ⟨hp,by omega,fresh u hp small ne⟩
    · by_cases mid : u≤30
      · have cases : u=26 ∨ u=27 ∨ u=28 ∨ u=29 ∨ u=30 := by omega
        have ne : u≠x := by omega
        rcases cases with h|h|h|h|h <;> subst u <;> simp [a,b,c,d,e,ne]
      · constructor
        · intro hu; exact (mid (cap _ hu)).elim
        · omega
  have root : 31∈s := by simp [s,gatePrefix]
  have last_append (a : List ℕ) (y : ℕ) : (a++[y]).getLast!=y := by simp
  have last : r.getLast!=s.getLast! := (last_append _ x).symm
  have balance := balanced_prefix n j (by omega)
  change ∑ v ∈ left n r, weight v = 1-((x%2 : ℕ):ℤ) at balance
  rw [key] at balance
  have done := gate_table a b c d e ⟨x,by omega⟩ xpos balance
  have real := build_same_left 31 nr root key last
  have empty : left n (build n 31 r) = ∅ := real.trans done
  ext u
  simp only [List.mem_toFinset,Finset.mem_Icc]
  constructor
  · exact build_bounds (n:=n) (f:=n) (r:=[n]) (by simp;omega) u
  · intro h
    have seen : u∈build n 31 r := by
      by_contra nope
      have e := (mem_left (r:=build n 31 r)).mpr ⟨h.1,h.2,nope⟩
      simp [empty] at e
    exact prefix_contained n (j+31) u (by simpa only [build_add] using seen)
#print axioms finish_below_twenty_five

/-- It suffices to reach the certified endgame once at every larger start. -/
theorem original_of_first_entry
    (entry : ∀ n : ℕ, 25<n → ∃ j : ℕ,
      let r := build n j [n]
      let x := r.getLast!
      x≤25 ∧ (∀ u, 1≤u → u≤25 → u≠x → u∉r) ∧
        (∀ u ∈ left n r, u≤30)) :
    type_of% @OMA.S_oeis_a088643.main := by
  intro n hn
  by_cases big : 25<n
  · obtain ⟨j,xlow,fresh,cap⟩ := entry n big
    exact finish_below_twenty_five n j (by omega) xlow fresh cap
  · interval_cases n <;> decide

#print axioms original_of_first_entry
end RocheRestart
