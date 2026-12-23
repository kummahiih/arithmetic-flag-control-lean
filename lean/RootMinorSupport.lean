import StabilityCoordinateBounds

/-! The root-minor support argument, expressed on characteristic
functions of subsets. A zero-sum embedded row relation gives the
signed replacement identities. The derivation of those identities
from the actual determinant, and Cauchy--Binet, remain external. -/

namespace RootMinorSupport

open OrthogonalComponents (sumTerms sumTerms_zero)
open WeightedFlagCertificate (square_nonnegative)

theorem nonzero_square (x : Int) (h : x≠0) : 1≤x*x := by
  have hn := square_nonnegative x
  have hz : x*x≠0 := by
    intro he
    rcases Int.mul_eq_zero.mp he with he | he <;> exact h he
  omega

theorem sum_erase {J : Type} [BEq J] [LawfulBEq J]
    (f : J → Int) (xs : List J) (a : J) (h : a∈xs) :
    sumTerms f xs=f a+sumTerms f (xs.erase a) := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons x xs ih =>
    by_cases he : x=a
    · subst x
      rw [List.erase_cons_head]
      rfl
    · have hnot : ¬(x==a)=true := fun hh => he (eq_of_beq hh)
      have ht : a∈xs := by
        rcases List.mem_cons.mp h with hs | hs
        · exact False.elim (he hs.symm)
        · exact hs
      rw [List.erase_cons_tail hnot]
      simp only [sumTerms,ih ht]
      omega

/-- Each different nonzero integer coordinate contributes at least one.
The witness list need not be in the ordering of the ambient list. -/
theorem square_count {J : Type} [BEq J] [LawfulBEq J]
    (w : J → Int) (xs ys : List J) (hn : xs.Nodup)
    (contained : ∀ x, x∈xs → x∈ys)
    (nonzero : ∀ x, x∈xs → w x≠0) :
    (xs.length : Int)≤sumTerms (fun j => w j*w j) ys := by
  induction xs generalizing ys with
  | nil =>
    exact OrthogonalComponents.sumTerms_nonnegative _ _ (fun j _ => square_nonnegative (w j))
  | cons x xs ih =>
    obtain ⟨hnot,htail⟩ := List.nodup_cons.mp hn
    have hx := contained x List.mem_cons_self
    have hsq := nonzero_square (w x) (nonzero x List.mem_cons_self)
    have hrest := ih (ys.erase x) htail
      (fun j hj => (List.mem_erase_of_ne (show j≠x from fun he => hnot (he ▸ hj))).mpr
        (contained j (List.mem_cons.mpr (Or.inr hj))))
      (fun j hj => nonzero j (List.mem_cons.mpr (Or.inr hj)))
    rw [sum_erase _ ys x hx]
    simp only [List.length_cons,Int.natCast_succ]
    omega

/-- Select one witness per row of a pivot minor. Pairwise disjointness
of the witness fibers prevents double counting. -/
theorem select_distinct {I J : Type} (is : List I) (R : I → J → Prop)
    (hn : is.Nodup)
    (existsW : ∀ i, i∈is → ∃ j, R i j)
    (disjoint : ∀ i i' j, i≠i' → R i j → R i' j → False) :
    ∃ js : List J, js.length=is.length ∧ js.Nodup ∧
      ∀ j, j∈js → ∃ i, i∈is ∧ R i j := by
  induction is with
  | nil => exact ⟨[],rfl,List.Pairwise.nil,fun j h => False.elim (List.not_mem_nil h)⟩
  | cons i is ih =>
    obtain ⟨hnot,htail⟩ := List.nodup_cons.mp hn
    obtain ⟨j,hj⟩ := existsW i List.mem_cons_self
    obtain ⟨js,hlen,hnd,hcover⟩ := ih htail
      (fun t ht => existsW t (List.mem_cons.mpr (Or.inr ht)))
    refine ⟨j::js,by simp [hlen],List.nodup_cons.mpr ⟨?_,hnd⟩,?_⟩
    · intro hm
      obtain ⟨t,ht,hr⟩ := hcover j hm
      exact disjoint i t j (fun he => hnot (he.symm ▸ ht)) hj hr
    · intro v hv
      rcases List.mem_cons.mp hv with he | hv
      · subst v
        exact ⟨i,List.mem_cons_self,hj⟩
      · obtain ⟨t,ht,hr⟩ := hcover v hv
        exact ⟨t,List.mem_cons.mpr (Or.inr ht),hr⟩

abbrev Support (I : Type) := I → Bool

def replaceRow {I : Type} [DecidableEq I] (p : Support I) (i o : I) : Support I :=
  fun j => if j=i then false else if j=o then true else p j

theorem replacement_removed {I : Type} [DecidableEq I] (p : Support I) (i o : I) :
    replaceRow p i o i=false := by simp [replaceRow]

theorem replacement_retained {I : Type} [DecidableEq I] (p : Support I)
    (i o j : I) (h : j≠i) (hp : p j=true) : replaceRow p i o j=true := by
  simp [replaceRow,h,hp]

/-- From a nonzero pivot and the signed zero-sum replacement equations,
derive k+1 distinct nonzero minor coordinates. The sign of a replaced
minor is immaterial; signs are supplied by the oriented row order. -/
theorem root_support {I : Type} [DecidableEq I]
    (p : Support I) (inside outside : List I)
    (w : Support I → Int) (sign : I → I → Int)
    (hn : inside.Nodup) (hin : ∀ i, i∈inside → p i=true)
    (hp : w p≠0)
    (relations : ∀ i, i∈inside →
      sumTerms (fun o => sign i o*w (replaceRow p i o)) outside = -w p) :
    ∃ js : List (Support I), js.length=inside.length+1 ∧ js.Nodup ∧
      ∀ j, j∈js → (j=p ∨ ∃ i o, i∈inside ∧ o∈outside ∧ j=replaceRow p i o) ∧ w j≠0 := by
  let R : I → Support I → Prop := fun i j =>
    p i=true ∧ ∃ o, o∈outside ∧ j=replaceRow p i o ∧ w j≠0
  have ex : ∀ i, i∈inside → ∃ j, R i j := by
    intro i hi
    classical
    by_cases h : ∃ j, R i j
    · exact h
    · have hz : sumTerms (fun o => sign i o*w (replaceRow p i o)) outside=0 := by
        apply sumTerms_zero
        intro o ho
        have hw : w (replaceRow p i o)=0 := by
          by_cases hw : w (replaceRow p i o)=0
          · exact hw
          · exact False.elim (h ⟨replaceRow p i o,hin i hi,o,ho,rfl,hw⟩)
        rw [hw,Int.mul_zero]
      have he := relations i hi
      exact False.elim (hp (by omega))
  have disjoint : ∀ i i' j, i≠i' → R i j → R i' j → False := by
    intro i i' j hne h h'
    obtain ⟨hi,o,ho,he,hw⟩ := h
    obtain ⟨hi',o',ho',he',hw'⟩ := h'
    have h₁ : j i=false := he.symm ▸ replacement_removed p i o
    have h₂ : j i=true := he'.symm ▸ replacement_retained p i' o' i hne hi
    rw [h₁] at h₂
    contradiction
  obtain ⟨js,hl,hd,hcover⟩ := select_distinct inside R hn ex disjoint
  refine ⟨p::js,by simp [hl],List.nodup_cons.mpr ⟨?_,hd⟩,?_⟩
  · intro hm
    obtain ⟨i,hi,hR⟩ := hcover p hm
    obtain ⟨hpi,o,ho,he,hw⟩ := hR
    have hz : p i=false := he ▸ replacement_removed p i o
    rw [hpi] at hz
    contradiction
  · intro j hj
    rcases List.mem_cons.mp hj with he | hm
    · subst j
      exact ⟨Or.inl rfl,hp⟩
    · obtain ⟨i,hi,hR⟩ := hcover j hm
      obtain ⟨_,o,ho,he,hw⟩ := hR
      exact ⟨Or.inr ⟨i,o,hi,ho,he⟩,hw⟩

/-- Root-lattice minor bound for a complete coordinate ledger: the
nonzero pivot plus one distinct replacement per pivot row contribute
at least k+1 to the sum of squared integral minors. -/
theorem root_minor_bound {I : Type} [DecidableEq I]
    (p : Support I) (inside outside : List I)
    (w : Support I → Int) (sign : I → I → Int)
    (all : List (Support I))
    (hn : inside.Nodup) (hin : ∀ i, i∈inside → p i=true)
    (hp : w p≠0) (hpall : p∈all)
    (hall : ∀ i o, i∈inside → o∈outside → replaceRow p i o∈all)
    (relations : ∀ i, i∈inside →
      sumTerms (fun o => sign i o*w (replaceRow p i o)) outside = -w p) :
    (inside.length : Int)+1≤sumTerms (fun j => w j*w j) all := by
  classical
  letI : BEq (Support I) := ⟨fun x y => decide (x=y)⟩
  letI : LawfulBEq (Support I) := {
    eq_of_beq := fun h => of_decide_eq_true h
    rfl := by intro x; exact decide_eq_true rfl }
  obtain ⟨js,hl,hd,hcover⟩ := root_support p inside outside w sign hn hin hp relations
  have hs := square_count w js all hd
    (fun j hj => by
      rcases (hcover j hj).1 with he | ⟨i,o,hi,ho,he⟩
      · rw [he]; exact hpall
      · rw [he]; exact hall i o hi ho)
    (fun j hj => (hcover j hj).2)
  rw [hl] at hs
  omega

end RootMinorSupport
