import TransformationAlgebra

/-! CXXIX–CXXX: guarded equality in the existing typed function model.
Kernel coverage is an explicit hypothesis, not a proof of rational
matrix rank, integral saturation, canonical slopes or Python execution. -/

namespace GuardedTransformation

open TransformationAlgebra

/-- Two parallel typed maps with a sufficient agreement predicate. -/
structure GuardedMap (A B : Type) where
  reference : A → B
  replacement : A → B
  guard : A → Prop
  agreement : ∀ x, guard x → reference x = replacement x

/-- A supplied parametrization of the entire detector kernel. -/
structure KernelChart (S A D : Type) where
  entry : S → A
  detector : A → D
  zero : D
  annihilates : ∀ s, detector (entry s) = zero
  covers : ∀ x, detector x = zero → ∃ s, entry s = x

theorem kernel_iff {S A D : Type} (chart : KernelChart S A D) (x : A) :
    chart.detector x = chart.zero ↔ ∃ s, chart.entry s = x := by
  constructor
  · exact chart.covers x
  · intro h
    obtain ⟨s, hs⟩ := h
    rw [← hs]
    exact chart.annihilates s

/-- Restricted equality and kernel coverage give whole-kernel agreement. -/
def ofKernel {S A B D : Type} (chart : KernelChart S A D)
    (r e : A → B)
    (h : ∀ s, r (chart.entry s) = e (chart.entry s)) : GuardedMap A B where
  reference := r
  replacement := e
  guard := fun x => chart.detector x = chart.zero
  agreement := by
    intro x hx
    obtain ⟨s, hs⟩ := chart.covers x hx
    rw [← hs]
    exact h s

/-- A correction through the detector vanishes on the kernel.
The neutral-value premise abstracts E = R + HB. -/
theorem factor_agreement {A B D : Type} (r e : A → B)
    (detector : A → D) (zero : D) (correct : B → D → B)
    (neutral : ∀ y, correct y zero = y)
    (factor : ∀ x, e x = correct (r x) (detector x))
    (x : A) (hx : detector x = zero) : r x = e x := by
  rw [factor x, hx, neutral]

def ordinary {A B : Type} (f : A → B) : GuardedMap A B where
  reference := f
  replacement := f
  guard := fun _ => True
  agreement := fun _ _ => rfl

/-- Pull the second guard back through the first replacement. -/
def compose {A B C : Type} (f : GuardedMap A B)
    (g : GuardedMap B C) : GuardedMap A C where
  reference := thenMap f.reference g.reference
  replacement := thenMap f.replacement g.replacement
  guard := fun x => f.guard x ∧ g.guard (f.replacement x)
  agreement := by
    intro x hx
    change g.reference (f.reference x) = g.replacement (f.replacement x)
    rw [f.agreement x hx.1]
    exact g.agreement (f.replacement x) hx.2

def pullback {S A B : Type} (entry : S → A)
    (f : GuardedMap A B) : GuardedMap S B :=
  compose (ordinary entry) f

theorem pullback_guard {S A B : Type} (entry : S → A)
    (f : GuardedMap A B) (s : S) :
    (pullback entry f).guard s ↔ f.guard (entry s) := by
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨True.intro, h⟩

/-- Equality of ordinary functions is licensed only after restriction. -/
theorem restricted_equality {S A B : Type} (f : GuardedMap A B)
    (entry : S → A) (h : ∀ s, f.guard (entry s)) :
    thenMap entry f.reference = thenMap entry f.replacement := by
  funext s
  exact f.agreement (entry s) (h s)

/-- An integral replacement supplies witnesses for integrality of a
restricted rational reference under the given embedding equation. -/
theorem restricted_image {S A B Q : Type} (r : A → Q) (e : A → B)
    (embed : B → Q) (entry : S → A)
    (h : ∀ s, r (entry s) = embed (e (entry s))) :
    ∀ s, ∃ y : B, r (entry s) = embed y := by
  intro s
  exact ⟨e (entry s), h s⟩

/-- A finite typed chain can change coefficient type at each step. -/
inductive Chain (A : Type) : Type → Type 1 where
  | nil : Chain A A
  | snoc {B C : Type} (prior : Chain A B)
      (step : GuardedMap B C) : Chain A C

def Chain.compile {A B : Type} (chain : Chain A B) : GuardedMap A B :=
  match chain with
  | .nil => ordinary id
  | .snoc prior step => compose (Chain.compile prior) step

theorem compile_snoc_guard {A B C : Type} (prior : Chain A B)
    (step : GuardedMap B C) (x : A) :
    (Chain.compile (.snoc prior step)).guard x ↔
      (Chain.compile prior).guard x ∧
        step.guard ((Chain.compile prior).replacement x) := by
  simp only [Chain.compile, compose]

theorem compile_snoc_replacement {A B C : Type} (prior : Chain A B)
    (step : GuardedMap B C) :
    (Chain.compile (.snoc prior step)).replacement =
      thenMap (Chain.compile prior).replacement step.replacement := by
  simp only [Chain.compile, compose]

theorem chain_restricted_equality {S A B : Type} (chain : Chain A B)
    (entry : S → A) (h : ∀ s, (Chain.compile chain).guard (entry s)) :
    thenMap entry (Chain.compile chain).reference =
      thenMap entry (Chain.compile chain).replacement :=
  restricted_equality (Chain.compile chain) entry h

/-- Further restriction preserves equality; no index formula is asserted. -/
theorem further_restriction {U S A B : Type} (f : GuardedMap A B)
    (entry : S → A) (small : U → S) (h : ∀ s, f.guard (entry s)) :
    thenMap (thenMap small entry) f.reference =
      thenMap (thenMap small entry) f.replacement :=
  restricted_equality f (thenMap small entry) (fun u => h (small u))

/-- The CXXIX integer coefficient chart. Canonicality and metric are
separate questions; the kernel here is exactly the first axis. -/
def axisChart : KernelChart Int (Int × Int) Int where
  entry := fun x => (x, 0)
  detector := fun x => x.2
  zero := 0
  annihilates := fun _ => rfl
  covers := by
    intro x hx
    exact ⟨x.1, Prod.ext rfl hx.symm⟩

def shear (x : Int × Int) : Int × Int := (x.1 + x.2, x.2)

def shearStep : GuardedMap (Int × Int) (Int × Int) :=
  ofKernel axisChart id shear (by
    intro s
    simp [axisChart, shear])

def swap (x : Int × Int) : Int × Int := (x.2, x.1)

theorem swap_guard_iff (x : Int × Int) :
    (pullback swap shearStep).guard x ↔ x.1 = 0 := by
  exact pullback_guard swap shearStep x

theorem swap_restricted :
    thenMap (fun x : Int => (0, x)) (pullback swap shearStep).reference =
      thenMap (fun x : Int => (0, x)) (pullback swap shearStep).replacement := by
  apply restricted_equality
  intro s
  exact (swap_guard_iff (0, s)).mpr rfl

/-- The old guard admits (1,0), but the transported maps disagree there. -/
theorem stale_guard_counterexample :
    shearStep.guard (1, 0) ∧
      (pullback swap shearStep).reference (1, 0) ≠
        (pullback swap shearStep).replacement (1, 0) := by
  constructor
  · rfl
  · intro h
    have hh := congrArg Prod.fst h
    change (0 : Int) = 1 at hh
    omega

def exampleChain : Chain (Int × Int) Int :=
  .snoc (.snoc (.snoc .nil (ordinary swap)) shearStep)
    (ordinary (fun x : Int × Int => x.1))

theorem example_chain_guard (x : Int × Int) :
    (Chain.compile exampleChain).guard x ↔ x.1 = 0 := by
  simp [exampleChain, Chain.compile, compose, ordinary, thenMap,
    shearStep, ofKernel, axisChart, swap]

theorem example_chain_restricted :
    thenMap (fun x : Int => (0, x)) (Chain.compile exampleChain).reference =
      thenMap (fun x : Int => (0, x)) (Chain.compile exampleChain).replacement := by
  apply chain_restricted_equality
  intro s
  exact (example_chain_guard (0, s)).mpr rfl

end GuardedTransformation
