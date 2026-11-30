import VacancyPath
import PairRepair

namespace RocheRestart.LeastPartner
open RocheRestart.Vacancies
open RocheRestart.VacancyPath

/-- Omitting a vertex that survives the entire scan leaves all matches intact. -/
theorem erase_survivor (es : List Edge) (s : Finset ℕ) {x : ℕ} (left : x∈scan es s) :
    scan es (s.erase x)=(scan es s).erase x := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have rem : x∈consume e s := scan_subset es _ left
    have equal : consume e (s.erase x)=(consume e s).erase x := by
      by_cases use : e.1∈s ∧ e.2∈s
      · simp only [consume,if_pos use] at rem ⊢
        obtain ⟨xb,r⟩ := Finset.mem_erase.mp rem
        have xa := (Finset.mem_erase.mp r).1
        have use' : e.1∈s.erase x ∧ e.2∈s.erase x :=
          ⟨Finset.mem_erase.mpr ⟨xa.symm,use.1⟩,Finset.mem_erase.mpr ⟨xb.symm,use.2⟩⟩
        rw [if_pos use']
        ext w;simp only [Finset.mem_erase];tauto
      · have no : ¬(e.1∈s.erase x ∧ e.2∈s.erase x) := fun ⟨a,b⟩ =>
          use ⟨(Finset.mem_erase.mp a).2,(Finset.mem_erase.mp b).2⟩
        simp only [consume,if_neg no,if_neg use]
    change scan es (consume e (s.erase x))=(scan es (consume e s)).erase x
    rw [equal];exact ih _ left

lemma order_prime {n : ℕ} {e : Edge} (m : e∈order n) : 1≤e.2 ∧ (e.1+e.2).Prime := by
  induction n with
  | zero => simp [order] at m
  | succ n ih =>
    rcases List.mem_append.mp m with p|t
    · obtain ⟨l,h,_,g⟩ := partners_from p
      exact ⟨h,l ▸ g⟩
    · exact ih t

private lemma shared_parity {e : Edge} {x y : ℕ} (j : Joins e x y)
    (good : e.2<e.1 ∧ 1≤e.2 ∧ (e.1+e.2).Prime) : x%2≠y%2 := by
  have p := good.2.2.eq_two_or_odd
  rcases j with rfl|rfl <;> simp at * <;> omega

/-- Along a decreasing list of canonical edges, values on the same side of
a discrepancy path only decrease. The preceding vertex supplies the bound
on the opposite side. -/
private lemma path_bound {es : List Edge} {x y : ℕ} (r : Route es x y)
    (sorted : es.Pairwise earlier) (edges : ∀ e∈es, e.2<e.1 ∧ 1≤e.2 ∧ (e.1+e.2).Prime) :
    (x%2=y%2 → y≤x) ∧
    (∀ e b, Joins e b x → e.2<e.1 → (∀ f∈es, earlier e f) → x%2≠y%2 → y<b) := by
  induction r with
  | done x => exact ⟨fun _ => le_rfl,fun _ _ _ _ _ bad => (bad rfl).elim⟩
  | @skip es x y f r ih =>
    obtain ⟨_,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨same,op⟩ := ih tail (fun e m => edges e (by simp [m]))
    exact ⟨same,fun e b join hi all => op e b join hi (fun g m => all g (by simp [m]))⟩
  | @move f es x z y join r ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    have good := edges f (by simp)
    have opposite := shared_parity join good
    obtain ⟨same,op⟩ := ih tail (fun e m => edges e (by simp [m]))
    constructor
    · intro eq
      exact (op f x join good.1 head (by omega)).le
    · intro e b j hi all diff
      have yz := same (by omega)
      exact lt_of_le_of_lt yz (two_transfers (all f (by simp)) hi good.1 j join)

private lemma weight_scan (n : ℕ) (es : List Edge) (sub : ∀ e∈es, e∈order n) (s : Finset ℕ) :
    ∑ w∈scan es s, weight w = ∑ w∈s, weight w := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    change ∑ w∈scan es (consume e s), weight w = _
    rw [ih (fun f m => sub f (by simp [m]))]
    have inOrder := sub e (by simp)
    have ne := (order_ends n e inOrder).1
    obtain ⟨pos,prime⟩ := order_prime inOrder
    have opp := prime.eq_two_or_odd
    unfold consume;split
    · rename_i used
      have bm := Finset.mem_erase.mpr ⟨ne.ne,used.2⟩
      have one := Finset.add_sum_erase s weight used.1
      have two := Finset.add_sum_erase (s.erase e.1) weight bm
      unfold weight at one two
      split_ifs at one two <;> simp_all [weight] <;> omega
    · rfl

/-- Among vertices whose additional deletion leaves a complete scan, the
single vacancy is the smallest one. It is itself always a valid choice. -/
theorem least_partner {n : ℕ} {s : Finset ℕ} {a : ℕ} (single : scan (order n) s={a}) :
    scan (order n) (s.erase a)=∅ ∧
    ∀ z∈s, scan (order n) (s.erase z)=∅ → z%2=a%2 ∧ a≤z := by
  constructor
  · rw [erase_survivor _ _ (by simp [single]),single];simp
  · intro z zm repair
    have near : Changed z (s.erase z) s :=
      Or.inl ⟨Finset.notMem_erase _ _,(Finset.insert_erase zm).symm⟩
    obtain ⟨y,path,delta⟩ := follows near (order n) (fun e m => (order_ends n e m).1.ne.symm)
    rw [repair,single] at delta
    have eq : y=a := by
      rcases delta with ⟨_,eq⟩|⟨_,eq⟩
      · simpa using eq.symm
      · have bad : y∈(∅:Finset ℕ) := eq ▸ Finset.mem_insert_self _ _
        simp at bad
    subst y
    have A := weight_scan n (order n) (fun _ m => m) s
    have B := weight_scan n (order n) (fun _ m => m) (s.erase z)
    rw [single] at A
    rw [repair] at B
    simp only [Finset.sum_singleton,Finset.sum_empty] at A B
    have balance := Finset.add_sum_erase s weight zm
    have same : z%2=a%2 := by
      have w : weight z=weight a := by omega
      unfold weight at w
      split_ifs at w <;> omega
    exact ⟨same,(path_bound path (order_sorted _) (fun e m =>
      ⟨(order_ends n e m).1,order_prime m⟩)).1 same⟩

#print axioms least_partner
end RocheRestart.LeastPartner
