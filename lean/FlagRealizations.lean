import BoundedFlagSearch
import AgreementLiftCount

/-!
Glue the index search to actual Hermite charts. The property tested on
a chart is defined by its diagonal blocks and adjacent slopes, independently
of enumeration. The canonical-filtration characterization is external.
-/

namespace FlagRealizations

open GeneralHermite BoundedFlagSearch ArithmeticGuards
open BlockHermiteCounting (allFibers splitChart)
open WeightedIndexEnumeration (Feasible weight count enumerate)
open AgreementLiftCount (Family ordinary extend)

abbrev FullChart (bs : List Stage) := Chart (dimension bs)

/-- Read the indices off the diagonal blocks. -/
def indices : (bs : List Stage) → FullChart bs → List Nat
  | [], _ => []
  | b::bs, H =>
    let z := splitChart (m := b.rank) (dimension bs) H
    pivotProduct z.left :: indices bs z.right

/-- Only the local tests. -/
def selected : (bs : List Stage) → FullChart bs → Prop
  | [], _ => True
  | b::bs, H =>
    let z := splitChart (m := b.rank) (dimension bs) H
    b.keep z.left = true ∧ selected bs z.right

/-- Direct flag criterion on a chart. No counts occur in this definition. -/
def passes : Previous → (bs : List Stage) → Nat → FullChart bs → Prop
  | _, [], _, _ => True
  | a, b::bs, p, H =>
    let z := splitChart (m := b.rank) (dimension bs) H
    let q := pivotProduct z.left
    b.keep z.left = true ∧ (p*p*a.det)^b.rank < (q*q*b.det)^a.rank ∧
      passes b.toPrevious bs q z.right

private theorem normal_parts {k d : Nat} (H : Chart (k+d)) (hn : Normal H) :
    Normal (splitChart d H).left ∧ Normal (splitChart d H).right := by
  have h := (BlockHermiteCounting.normal_join (splitChart d H).left
    (splitChart d H).right (splitChart d H).cross).mp
      (by rwa [BlockHermiteCounting.join_split_chart])
  exact ⟨h.1,h.2.1⟩

theorem passes_iff (a : Previous) (bs : List Stage) (p : Nat) (H : FullChart bs)
    (hn : Normal H) :
    passes a bs p H ↔ selected bs H ∧ Feasible (blocks a bs) p (indices bs H) := by
  induction bs generalizing a p with
  | nil => exact ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩
  | cons b bs ih =>
    let z := splitChart (m := b.rank) (dimension bs) H
    let q := pivotProduct z.left
    obtain ⟨hl,hr⟩ := normal_parts (k := b.rank) (d := dimension bs) H hn
    have tail := ih b.toPrevious q z.right hr
    constructor
    · rintro ⟨hk,hv,ht⟩
      have h := tail.mp ht
      have mem := (local_mem b q z.left).mpr ⟨hl,rfl,hk⟩
      exact ⟨⟨hk,h.1⟩,⟨IndexCharts.pivot_pos _ hl, decide_eq_true hv,
        List.length_pos_of_mem mem⟩,h.2⟩
    · rintro ⟨⟨hk,hs⟩,⟨_,hv,_⟩,ht⟩
      exact ⟨hk,of_decide_eq_true hv,tail.mpr ⟨hs,ht⟩⟩

theorem index_product (bs : List Stage) (H : FullChart bs) :
    pivotProduct H = productTerms (indices bs H) := by
  induction bs with
  | nil => change Chart 0 at H; cases H; rfl
  | cons b bs ih =>
    exact (AgreementLiftCount.split_index (k := b.rank) (d := dimension bs) H).trans
      (congrArg (fun z => pivotProduct (splitChart (m := b.rank) (dimension bs) H).left * z)
        (ih (splitChart (m := b.rank) (dimension bs) H).right))

/-- All charts over one tuple. The slope test will be applied to tuples. -/
def fiber : (bs : List Stage) → List Nat → List (FullChart bs)
  | [], [] => [.empty]
  | b::bs, q::qs => allFibers (fiber bs qs) (localCharts b q)
  | [], _::_ => []
  | _::_, [] => []

theorem fiber_mem (bs : List Stage) (qs : List Nat) (H : FullChart bs) :
    H ∈ fiber bs qs ↔ Normal H ∧ indices bs H = qs ∧ selected bs H := by
  induction bs generalizing qs with
  | nil =>
    change Chart 0 at H
    cases H
    cases qs with
    | nil => exact ⟨fun _ => ⟨trivial,rfl,trivial⟩,fun _ => List.mem_cons_self⟩
    | cons => exact ⟨fun h => False.elim (List.not_mem_nil h), fun h => nomatch h.2.1⟩
  | cons b bs ih =>
    cases qs with
    | nil => exact ⟨fun h => False.elim (List.not_mem_nil h), fun h => nomatch h.2.1⟩
    | cons q qs =>
      change H ∈ allFibers (fiber bs qs) (localCharts b q) ↔ _
      refine (BlockHermiteCounting.allFibers_mem (localCharts b q) (fiber bs qs) H).trans ?_
      constructor
      · rintro ⟨A,B,hA,hB,hH⟩
        obtain ⟨ha,hq,hk⟩ := (local_mem _ _ _).mp hA
        obtain ⟨hb,hqs,hs⟩ := (ih qs B).mp hB
        obtain ⟨hn,hl,hr⟩ := (BlockHermiteCounting.lifts_complete A B H ha hb).mp hH
        refine ⟨hn, ?_, ?_⟩
        · exact congr (congrArg List.cons ((congrArg pivotProduct hl).trans hq))
            ((congrArg (indices bs) hr).trans hqs)
        · exact ⟨(congrArg b.keep hl).trans hk, (congrArg (selected bs) hr).mpr hs⟩
      · rintro ⟨hn,he,hk,hs⟩
        obtain ⟨ha,hb⟩ := normal_parts (k := b.rank) (d := dimension bs) H hn
        obtain ⟨hq,hqs⟩ := List.cons.inj he
        exact ⟨_,_,(local_mem _ _ _).mpr ⟨ha,hq,hk⟩,(ih qs _).mpr ⟨hb,hqs,hs⟩,
          (BlockHermiteCounting.lifts_complete _ _ _ ha hb).mpr ⟨hn,rfl,rfl⟩⟩

theorem fiber_nodup (bs : List Stage) (qs : List Nat) : (fiber bs qs).Nodup := by
  induction bs generalizing qs with
  | nil =>
    cases qs with
    | nil => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    | cons => exact List.nodup_nil
  | cons b bs ih =>
    cases qs with
    | nil => exact List.nodup_nil
    | cons q qs => exact BlockHermiteCounting.allFibers_nodup _ _ (local_nodup b q) (ih qs)

/-- Equation (2), with tail dimensions computed from the actual ranks. -/
theorem fiber_length (a : Previous) (bs : List Stage) (qs : List Nat) :
    (fiber bs qs).length = weight (blocks a bs) qs := by
  induction bs generalizing a qs with
  | nil => cases qs <;> rfl
  | cons b bs ih =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      exact (BlockHermiteCounting.allFibers_length (localCharts b q) (fiber bs qs) q
        (fun H hH => ((local_mem _ _ H).mp hH).2.1)).trans
        (congrArg (fun z => (localCharts b q).length * q ^ dimension bs * z) (ih b.toPrevious qs))

/-- Equations (1) and (2) combined. At every m the rows are precisely
the normal charts of index m passing the direct criterion, without repeats. -/
def family (a : Previous) (bs : List Stage) (p : Nat) : Family (passes a bs p) where
  rows m := (enumerate (blocks a bs) p m).flatMap (fiber bs)
  mem m H := by
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨qs,hq,hH⟩
      obtain ⟨hf,he⟩ := (WeightedIndexEnumeration.enumerate_complete _ _ _ _).mp hq
      obtain ⟨hn,rfl,hs⟩ := (fiber_mem _ _ _).mp hH
      exact ⟨hn,(index_product bs H).trans he,(passes_iff _ _ _ _ hn).mpr ⟨hs,hf⟩⟩
    · rintro ⟨hn,he,hp⟩
      obtain ⟨hs,hf⟩ := (passes_iff _ _ _ _ hn).mp hp
      exact ⟨indices bs H,(WeightedIndexEnumeration.enumerate_complete _ _ _ _).mpr
        ⟨hf,(index_product bs H).symm.trans he⟩,(fiber_mem _ _ _).mpr ⟨hn,rfl,hs⟩⟩
  nodup m := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun qs _ => fiber_nodup _ _, List.Pairwise.imp ?_
      (WeightedIndexEnumeration.enumerate_nodup _ _ _)⟩
    intro qs ts hne H hx G hy he
    subst G
    exact hne (((fiber_mem _ _ _).mp hx).2.1.symm.trans ((fiber_mem _ _ _).mp hy).2.1)

theorem family_count (a : Previous) (bs : List Stage) (p m : Nat) :
    (family a bs p).count m = count (blocks a bs) p m := by
  rw [WeightedIndexEnumeration.count_exact]
  change ((enumerate (blocks a bs) p m).flatMap (fiber bs)).length = _
  induction enumerate (blocks a bs) p m with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons, List.length_append, fiber_length a, ih]
    rfl

def minimumIndex (bs : List Stage) := productTerms (solve start bs 0)

/-- At the computed product there are exactly W(g) charts, at least one.
Every competing chart is componentwise dominated; equality determines
its entire index tuple, without asserting uniqueness of the chart. -/
theorem realization_minimum (bs : List Stage) :
    let X := family start bs 0
    let g := solve start bs 0
    let m := minimumIndex bs
    0 < X.count m ∧ X.count m = weight (blocks start bs) g ∧
    ∀ H, Normal H → passes start bs 0 H →
      ArithmeticFlagControl.PositiveLE g (indices bs H) ∧ m ≤ pivotProduct H ∧
        (m = pivotProduct H ↔ g = indices bs H) := by
  obtain ⟨hf,hop,hc⟩ := solve_spec start bs 0
  have he := family_count start bs 0 (minimumIndex bs)
  refine ⟨he.symm ▸ WeightedIndexEnumeration.count_nonzero_of_feasible _ _ _ _ hf rfl,
    he.trans hc,?_⟩
  intro H hn hp
  rw [index_product bs H]
  exact hop _ ((passes_iff _ _ _ _ hn).mp hp).2

/-- Equation (7) for this same family. No minimum or feasibility hypothesis. -/
theorem ambient_optimum (bs : List Stage) (d : Nat) :
    let X := extend (family start bs 0) (ordinary d)
    let m := minimumIndex bs
    X.count m = weight (blocks start bs) (solve start bs 0) * m^d ∧
      0 < X.count m ∧ ∀ u, 0 < X.count u → m ≤ u := by
  obtain ⟨hp,he,hop⟩ := realization_minimum bs
  have h := AgreementLiftCount.ambient_minimum (family start bs 0) d (minimumIndex bs) hp
    (by
      intro u hu
      obtain ⟨H,hH⟩ := List.length_pos_iff_exists_mem.mp hu
      obtain ⟨hn,hi,hpass⟩ := ((family start bs 0).mem u H).mp hH
      exact Nat.le_trans (hop H hn hpass).2.1 (Nat.le_of_eq hi))
  rw [he] at h
  exact h

end FlagRealizations
