import LeastPartner
import TwoPairs
namespace RocheRestart.IntervalVacancies
open RocheRestart.Vacancies (order scan)
open RocheRestart.StablePairs (Paired)
open RocheRestart.OnePair (Nagura)
open RocheRestart.PairRepair (Absorbs countParity)

/-- Any specified valid repair bounds the unmatched vertex in both value
and parity. -/
lemma bounded_by_repair {n : ℕ} {s : Finset ℕ} (good : Paired s) {x z : ℕ}
    (bounds : ∀ w∈s, 1≤w ∧ w≤n) (xm : x∈s) (zm : z∈s) (ne : z≠x)
    (repaired : Paired ((s.erase x).erase z)) :
    ∃ a∈s.erase x, a≤z ∧ a%2=z%2 ∧ scan (order n) (s.erase x)={a} := by
  have zero := (Vacancies.canonical_iff n s bounds).mp good
  obtain ⟨a,single⟩ := Vacancies.one_vacancy (fun e m => (Vacancies.order_ends n e m).1.ne.symm) zero xm
  have az := (LeastPartner.least_partner single).2 z (Finset.mem_erase.mpr ⟨ne,zm⟩)
    ((Vacancies.canonical_iff n _ (fun w m => bounds w (Finset.mem_erase.mp (Finset.mem_erase.mp m).2).2)).mp repaired)
  have am := Vacancies.scan_subset (order n) (s.erase x) (show a∈scan (order n) (s.erase x) by simp [single])
  exact ⟨a,am,az.2,az.1.symm,single⟩

/-- The exact vacancy on any initial even interval: deleting an even
number leaves 1, and deleting an odd number leaves 2. -/
theorem intact_even (estimate : Nagura) {n x : ℕ} (even : n%2=0)
    (xm : x∈Finset.Icc 1 n) :
    scan (order n) ((Finset.Icc 1 n).erase x)={if x%2=0 then 1 else 2} := by
  let S := Finset.Icc 1 n
  let z : ℕ := if x%2=0 then 1 else 2
  obtain ⟨xp,xn⟩ := Finset.mem_Icc.mp xm
  have prop : 1≤z ∧ z≤n ∧ x%2≠z%2 ∧ z≤2 := by dsimp [z];split <;> omega
  have zm : z∈S := Finset.mem_Icc.mpr ⟨prop.1,prop.2.1⟩
  have zne : z≠x := by intro eq;exact prop.2.2.1 (eq ▸ rfl)
  have good : Paired S := StablePairs.interval_paired 1 (Or.inl rfl) n (by omega)
  have repair := OnePair.delete_one_pair estimate even xm zm prop.2.2.1
  have setEq : (S.erase x).erase z=S \ {x,z} := by ext w;simp;tauto
  obtain ⟨a,mem,high,par,done⟩ := bounded_by_repair (n:=n) good
    (fun _ m => Finset.mem_Icc.mp m) xm zm zne (setEq ▸ repair)
  have ap := (Finset.mem_Icc.mp (Finset.mem_erase.mp mem).2).1
  have eq : a=z := by omega
  rwa [eq] at done

/-- In any interval with a protected deletion budget, the vacancy after a
new deletion cannot exceed the lowest untouched legal repair of the opposite
parity. The budget is consumed equally on both sides. -/
theorem protected_pair {base missing : Finset ℕ} {n d floor x z : ℕ}
    (absorb : Absorbs base (d+1) floor) (bounds : ∀ w∈base, 1≤w ∧ w≤n)
    (sub : missing⊆base) (guard : ∀ w∈missing, floor<w)
    (same : countParity missing 0=countParity missing 1) (few : countParity missing 0≤d)
    (xFree : x∈base \ missing) (zFree : z∈base \ missing)
    (xHigh : floor<x) (zHigh : floor<z) (opposite : x%2≠z%2) :
    ∃ a∈(base \ missing).erase x, a≤z ∧ a%2=z%2 ∧
      scan (order n) ((base \ missing).erase x)={a} := by
  have good := absorb missing sub guard same (by omega)
  let D := insert x (insert z missing)
  obtain ⟨xm,xf⟩ := Finset.mem_sdiff.mp xFree
  obtain ⟨zm,zf⟩ := Finset.mem_sdiff.mp zFree
  have diff : x≠z := by rintro rfl;exact opposite rfl
  have counts (p : ℕ) (p0 : p≤1) : countParity D p=countParity missing p+1 := by
    dsimp [D]
    rw [PairRepair.count_insert (show x∉insert z missing by simp [diff,xf]),PairRepair.count_insert zf]
    split_ifs <;> omega
  have repair : Paired (base \ D) := by
    apply absorb D
    · exact Finset.insert_subset xm (Finset.insert_subset zm sub)
    · intro w m
      rcases Finset.mem_insert.mp m with rfl|m
      · exact xHigh
      rcases Finset.mem_insert.mp m with rfl|m
      · exact zHigh
      · exact guard _ m
    · rw [counts 0 (by decide),counts 1 (by decide),same]
    · rw [counts 0 (by decide)];omega
  have eq : ((base \ missing).erase x).erase z=base \ D := by ext w;simp [D];tauto
  exact bounded_by_repair good (fun w m => bounds w (Finset.mem_sdiff.mp m).1)
    xFree zFree diff.symm (eq ▸ repair)

/-- A complete interval with capacity d+1 still confines a new vacancy to
the first 2(d+1) positions above the protected floor after d balanced losses
of each parity. Positions below the floor can also be the final vacancy. -/
theorem confined {lo n d floor x : ℕ} {M : Finset ℕ}
    (lp : 1≤lo) (lf : lo≤floor+1) (absorb : Absorbs (Finset.Icc lo n) (d+1) floor)
    (sub : M⊆Finset.Icc lo n) (guard : ∀ w∈M, floor<w)
    (bal : countParity M 0=countParity M 1) (few : countParity M 0≤d)
    (xm : x∈Finset.Icc lo n \ M) (high : floor<x) :
    ∃ a≤floor+2*(d+1), scan (order n) ((Finset.Icc lo n \ M).erase x)={a} := by
  have bnds (w) (m : w∈Finset.Icc lo n) : 1≤w ∧ w≤n :=
    ⟨lp.trans (Finset.mem_Icc.mp m).1,(Finset.mem_Icc.mp m).2⟩
  by_cases small : n≤floor+2*(d+1)
  · have paired := absorb M sub guard bal (by omega)
    have complete := (Vacancies.canonical_iff n _ (fun w m => bnds w (Finset.mem_sdiff.mp m).1)).mp paired
    obtain ⟨a,isA⟩ := Vacancies.one_vacancy (fun e m => (Vacancies.order_ends n e m).1.ne.symm) complete xm
    have m := Vacancies.scan_subset (order n) ((Finset.Icc lo n \ M).erase x)
      (show a∈scan (order n) _ by simp [isA])
    exact ⟨a,((bnds a (Finset.mem_sdiff.mp (Finset.mem_erase.mp m).2).1).2).trans small,isA⟩
  let b := if (floor+1)%2=x%2 then floor+2 else floor+1
  have props : floor<b ∧ b≤floor+2 ∧ b%2≠x%2 := by dsimp [b];split <;> omega
  let f := fun i : ℕ => b+2*i
  have fresh : ∃ i, i<d+1 ∧ f i∉M := by
    by_contra! all
    have bill : (Finset.range (d+1)).card ≤ (M.filter (fun w => w%2=b%2)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro i r
        exact Finset.mem_filter.mpr ⟨all i (Finset.mem_range.mp r),by dsimp [f];omega⟩
      · intro i _ j _ eq;dsimp [f] at eq;omega
    change (Finset.range (d+1)).card ≤ countParity M (b%2) at bill
    rw [Finset.card_range] at bill
    rcases (show b%2=0 ∨ b%2=1 by omega) with e|e <;> rw [e] at bill <;> omega
  obtain ⟨i,ib,un⟩ := fresh
  have zcap : f i≤floor+2*(d+1) := by dsimp [f];omega
  have zlo : floor<f i := by dsimp [f];omega
  have zp : x%2≠f i%2 := by dsimp [f];omega
  have free : f i∈Finset.Icc lo n \ M := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,un⟩
  obtain ⟨a,_,le,_,eq⟩ := protected_pair absorb bnds sub guard bal few xm free high zlo zp
  exact ⟨a,le.trans zcap,eq⟩

/-- For an even interval starting at 1, one prior balanced pair of losses
above 5 means the new single vacancy always belongs to 1 through 9. -/
theorem within_nine (estimate : Nagura) {n x : ℕ} {M : Finset ℕ} (even : n%2=0)
    (sub : M⊆Finset.Icc 1 n) (guard : ∀ w∈M, 5<w)
    (same : countParity M 0=countParity M 1) (few : countParity M 0≤1)
    (xm : x∈Finset.Icc 1 n \ M) (high : 5<x) :
    ∃ a≤9, scan (order n) ((Finset.Icc 1 n \ M).erase x)={a} :=
  confined (d:=1) (by decide) (by decide) (TwoPairs.two_even estimate n even) sub guard same few xm high

/-- On the odd interval starting at 2, the corresponding upper bound is 12. -/
theorem within_twelve (estimate : Nagura) {n x : ℕ} {M : Finset ℕ} (odd : n%2=1)
    (sub : M⊆Finset.Icc 2 n) (guard : ∀ w∈M, 8<w)
    (same : countParity M 0=countParity M 1) (few : countParity M 0≤1)
    (xm : x∈Finset.Icc 2 n \ M) (high : 8<x) :
    ∃ a≤12, scan (order n) ((Finset.Icc 2 n \ M).erase x)={a} :=
  confined (d:=1) (by decide) (by decide) (TwoPairs.two_odd estimate n odd) sub guard same few xm high

#print axioms intact_even
#print axioms protected_pair
#print axioms within_nine
#print axioms within_twelve
end RocheRestart.IntervalVacancies
