import FiniteRows

namespace RocheRestart.FastRows
open FiniteRows

/-- Arithmetic bit lookup keeps long recursive shift terms out of kernel evaluation. -/
def bitAt (mask index : ℕ) := mask / 2^index % 2 == 1

def greatest (ok : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | v+1 => if ok (v+1) then v+1 else greatest ok v

def runFast (P n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, bits, _ => bits == 0
  | fuel+1, x, bits, top =>
      if bits = 0 then true
      else if x < n ∧ bits=2^x-2 then true
      else
        let top' := greatest (bitAt bits) top
        let z := greatest (fun v => bitAt bits v && bitAt P (v+x)) top'
        if z = 0 then false
        else runFast P n fuel z (bits - 2^z) top'

def rowFast (P n : ℕ) := runFast P n n n (2^n-2) (n-1)
lemma bitAt_eq (x i : ℕ) : bitAt x i=x.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp [bitAt]

lemma remove_bit {b i : ℕ} (present : b.testBit i=true) : b - 2^i = b ^^^ 2^i := by
  let k := 2^i
  let r := b%k
  let q := b/k/2
  have rk : r<k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have rem : b/k%2=1 := by
    simpa only [k,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] using present
  have e := Nat.mod_add_div b k
  have t := Nat.mod_add_div (b/k) 2
  change _+2*q=_ at t
  rw [rem] at t
  have dec : b=2^(i+1)*q+(k+r) := by
    rw [pow_succ,←show k=2^i from rfl]
    change r+k*(b/k)=b at e
    rw [←t] at e
    nlinarith only [e]
  have diff : b-2^i=2^(i+1)*q+r := by change b-k=_; omega
  have up : k+r<2^(i+1) := by rw [pow_succ];change k+r<k*2;omega
  have sm : r<2^(i+1) := by omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [diff,dec,Nat.testBit_xor,Nat.testBit_two_pow,Nat.testBit_two_pow_mul_add _ sm,
    Nat.testBit_two_pow_mul_add _ up]
  by_cases lt : j < i
  · simp [show j < i+1 by omega,show i≠j by omega,k,Nat.testBit_two_pow_add_gt lt]
  · by_cases eq : j=i
    · subst j
      simp [k,Nat.testBit_two_pow_add_eq]
    · simp [show ¬ j < i+1 by omega,Ne.symm eq]

lemma greatest_spec (ok : ℕ → Bool) (h : ℕ) :
    greatest ok h ≤ h ∧ (greatest ok h ≠ 0 → ok (greatest ok h)=true) ∧
    (∀ i, i≤h → ok i=true → i≤greatest ok h) := by
  induction h with
  | zero => simp [greatest]
  | succ h ih =>
    by_cases test : ok (h+1)=true
    · simp [greatest,test]; omega
    · rw [greatest,if_neg test]
      refine ⟨ih.1.trans (by omega),ih.2.1,?_⟩
      intro i hi v
      apply ih.2.2 _ _ v
      by_contra! a
      have eq : i=h+1 := by omega
      subst i
      exact test v

lemma initial_arith (n : ℕ) : initial n = 2^n-2 := by
  cases n with
  | zero => decide
  | succ k =>
    simp only [initial,Nat.add_sub_cancel,Nat.shiftLeft_eq,pow_succ]
    have := Nat.two_pow_pos k
    omega

lemma fast_sound (P n f x bits top : ℕ)
    (range : ∀ v, bits.testBit v=true → 0<v ∧ v≤top)
    (yes : runFast P n f x bits top=true) : run P n f x bits=true := by
  induction f generalizing x bits top with
  | zero => exact yes
  | succ f ih =>
    by_cases empty : bits=0
    · simp [run,empty]
    by_cases reuse : x<n ∧ bits=initial x
    · simp [run,reuse]
    have no : ¬(x<n ∧ bits=2^x-2) := by rwa [←initial_arith]
    let t := greatest (bitAt bits) top
    let ok := fun v => bitAt bits v && bitAt P (v+x)
    let z := greatest ok t
    have ts := greatest_spec (bitAt bits) top
    have zs := greatest_spec ok t
    have bit (v : ℕ) : (choices P bits x).testBit v = ok v := by
      simp [choices,ok,bitAt_eq,Nat.add_comm]
    have inside (v : ℕ) (vbit : bits.testBit v=true) : v≤t :=
      ts.2.2 v (range v vbit).2 (by rwa [bitAt_eq])
    change (if bits=0 then true else if x<n ∧ bits=2^x-2 then true else
      if z=0 then false else runFast P n f z (bits-2^z) t)=true at yes
    simp only [if_neg empty,if_neg no] at yes
    by_cases dead : z=0
    · simp [dead] at yes
    have hit := zs.2.1 dead
    change (bitAt bits z && bitAt P (z+x)) = true at hit
    obtain ⟨bz,pz⟩ := Bool.and_eq_true_iff.mp hit
    rw [bitAt_eq] at bz
    have positive : (choices P bits x)≠0 := by
      intro zero
      have zb : (choices P bits x).testBit z=true := (bit z).trans (zs.2.1 dead)
      simp [zero] at zb
    let y := (choices P bits x).log2
    have ybit := Nat.testBit_log2 positive
    change (choices P bits x).testBit y=true at ybit
    rw [bit] at ybit
    have by' : bits.testBit y=true := by
      have := (Bool.and_eq_true_iff.mp (show (bitAt bits y && bitAt P (y+x))=true from ybit)).1
      rwa [bitAt_eq] at this
    have yz : y≤z := zs.2.2 y (inside y by') ybit
    have zb : (choices P bits x).testBit z=true := (bit z).trans (zs.2.1 dead)
    have bound := Nat.ge_two_pow_of_testBit zb
    have bound' := (Nat.log2_eq_iff (n:=choices P bits x) (k:=y) positive).mp rfl
    have eq : z=y := by
      by_contra! neq
      have := Nat.pow_le_pow_of_le (a:=2) (by decide) (show y+1≤z by omega)
      omega
    have nextRange (v : ℕ) (present : (bits-2^z).testBit v=true) : 0<v ∧ v≤t := by
      rw [remove_bit bz,Nat.testBit_xor,Nat.testBit_two_pow] at present
      by_cases e : v=z
      · subst v;simp [bz] at present
      · have vb : bits.testBit v=true := by simpa [Ne.symm e] using present
        exact ⟨(range v vb).1,inside v vb⟩
    have replay :=  ih _ _ _ nextRange (by simpa [dead] using yes)
    rw [remove_bit bz,eq] at replay
    simpa only [run,if_neg empty,if_neg reuse,if_neg positive] using replay

lemma row_fast_sound (P n : ℕ) (ok : rowFast P n=true) : rowTest P n=true := by
  apply fast_sound P n n n (initial n) (n-1)
  · intro v hv
    have m := (initial_ok n v).mp hv
    obtain ⟨lo,le,fresh⟩ := mem_left.mp m
    have ne : v≠n := by simpa using fresh
    omega
  · simpa only [rowFast,initial_arith] using ok

lemma allBlock_of_all {ok : ℕ → Bool} (off d : ℕ)
    (h : ∀ i, off ≤ i → i < off+2^d → ok i=true) : allBlock ok off d=true := by
  induction d generalizing off with
  | zero => exact h off (by omega) (by simp)
  | succ d ih =>
    rw [allBlock,Bool.and_eq_true]
    rw [pow_succ] at h
    exact ⟨ih _ (by intros; apply h <;> omega),ih _ (by intros; apply h <;> omega)⟩

#print axioms row_fast_sound
end RocheRestart.FastRows
