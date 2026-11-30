import PairRepair

namespace RocheRestart.PairCertificates
open RocheRestart.StablePairs (Paired)
open RocheRestart.PairRepair (Absorbs countParity)

def checkPairs : ℕ → Finset ℕ → Bool
  | 0, s => decide (s=∅)
  | fuel+1, s =>
      if hs : s.Nonempty then
        let x := s.max' hs
        let choices := (s.erase x).filter fun y => (x+y).Prime
        if hy : choices.Nonempty then
          let y := choices.max' hy
          checkPairs fuel ((s.erase x).erase y)
        else false
      else true

lemma checkPairs_sound (fuel : ℕ) (s : Finset ℕ) (ok : checkPairs fuel s=true) : Paired s := by
  induction fuel generalizing s with
  | zero => have eq : s=∅ := by simpa [checkPairs] using ok
            exact eq ▸ Paired.empty
  | succ f ih =>
    by_cases hs : s.Nonempty
    · let x := s.max' hs
      let choices := (s.erase x).filter fun y => (x+y).Prime
      by_cases hy : choices.Nonempty
      · let y := choices.max' hy
        have em : y ∈ choices := choices.max'_mem hy
        obtain ⟨ym,pr⟩ := Finset.mem_filter.mp em
        obtain ⟨ne,yS⟩ := Finset.mem_erase.mp ym
        have xm : x∈s := s.max'_mem hs
        have shorter : checkPairs f ((s.erase x).erase y)=true := by
          simpa only [checkPairs,dif_pos hs,dif_pos hy,x,y,choices] using ok
        have eq : insert x (insert y ((s.erase x).erase y))=s := by
          rw [Finset.insert_erase ym,Finset.insert_erase xm]
        rw [←eq]
        apply Paired.pair (lt_of_le_of_ne (s.le_max' _ yS) ne) (Finset.notMem_erase _ _) _ pr _ (ih _ shorter)
        · intro z zm
          obtain ⟨zx,zS⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp zm).2
          exact lt_of_le_of_ne (s.le_max' _ zS) zx
        · intro z zm prime
          exact choices.le_max' _ (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp zm).2,prime⟩)
      · have bad : checkPairs (f+1) s=false := by
          simp only [checkPairs,dif_pos hs];exact dif_neg hy
        rw [bad] at ok;contradiction
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hs] using Paired.empty

def checkMissing (base : Finset ℕ) (d : ℕ) (m : Finset ℕ) : Bool :=
  if countParity m 0=countParity m 1 ∧ countParity m 0≤d then checkPairs base.card (base \ m)
  else true

def holds {α : Type} [DecidableEq α] (s : Finset α) (f : α → Bool) : Bool :=
  decide (∀ x ∈ s, f x = true)

lemma holds_at {α : Type} [DecidableEq α] {s : Finset α} {f : α → Bool}
    (yes : holds s f=true) {x} (xm : x∈s) : f x=true :=
  (of_decide_eq_true (p:=∀ x ∈ s, f x=true) yes) x xm

/-- Enumerate the even and odd deleted sets separately, so the search grows
with the number of deletions rather than the cardinality of the entire interval. -/
def checkAbsorbs (a n d floor : ℕ) : Bool :=
  let base := Finset.Icc a n
  let candidates := base.filter fun y => floor<y
  let ev := candidates.filter fun y => y%2=0
  let od := candidates.filter fun y => y%2=1
  holds (Finset.range (d+1)) fun k => holds (ev.powersetCard k) fun e =>
    holds (od.powersetCard k) fun o => checkMissing base d (e ∪ o)

theorem checkAbsorbs_sound {a n d floor : ℕ} (ok : checkAbsorbs a n d floor=true) :
    Absorbs (Finset.Icc a n) d floor := by
  let base := Finset.Icc a n
  intro m sub pos equal limit
  let e := m.filter fun z => z%2=0
  let o := m.filter fun z => z%2=1
  have split : e ∪ o=m := by
    ext z
    by_cases old : z∈m
    · simp [e,o,old];omega
    · simp [e,o,old]
  have es : e ⊆ (base.filter fun y => floor<y).filter fun y => y%2=0 := by
    intro z zm
    obtain ⟨mZ,par⟩ := Finset.mem_filter.mp zm
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sub mZ,pos _ mZ⟩,par⟩
  have os : o ⊆ (base.filter fun y => floor<y).filter fun y => y%2=1 := by
    intro z zm
    obtain ⟨mZ,par⟩ := Finset.mem_filter.mp zm
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sub mZ,pos _ mZ⟩,par⟩
  unfold checkAbsorbs at ok
  have yes := holds_at (holds_at (holds_at ok (x:=countParity m 0) (Finset.mem_range.mpr (by omega)))
    (x:=e) (Finset.mem_powersetCard.mpr ⟨es,rfl⟩)) (x:=o) (Finset.mem_powersetCard.mpr ⟨os,equal.symm⟩)
  rw [split] at yes
  exact checkPairs_sound _ _ (by simpa only [checkMissing,if_pos (And.intro equal limit)] using yes)

#print axioms checkAbsorbs_sound
end RocheRestart.PairCertificates
