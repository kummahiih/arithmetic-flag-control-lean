import IndexCharts
import ScaledThreshold
import WeightedIndexEnumeration

/-!
Theorems 3.2 and 5.1, arithmetic part. A common scaling of the underlying
metric makes each projected Gram determinant integral. The geometry is
supplied as a Boolean test on a *single* block chart. We require one
normalized witness per block and acceptance of all its positive dilates.
No feasible tuple, monotonicity of the local test in the index, or table
of local counts is required.
-/

namespace BoundedFlagSearch

open GeneralHermite ScaledThreshold ArithmeticGuards
open WeightedIndexEnumeration

structure Previous where
  rank : Nat
  positive : 0 < rank
  det : Nat

def start : Previous := ⟨1, by decide, 0⟩

structure Stage extends Previous where
  det_pos : 0 < det
  keep : Chart rank → Bool
  seed : Chart rank
  normal : Normal seed
  scaled : ∀ d, 0 < d → keep (dilate d seed) = true

def localCharts (b : Stage) (q : Nat) :=
  (IndexCharts.charts b.rank q).filter b.keep

theorem local_mem (b : Stage) (q : Nat) (H : Chart b.rank) :
    H ∈ localCharts b q ↔ Normal H ∧ pivotProduct H = q ∧ b.keep H = true := by
  rw [localCharts, List.mem_filter, IndexCharts.charts_mem, and_assoc]

theorem local_nodup (b : Stage) (q : Nat) : (localCharts b q).Nodup :=
  List.Nodup.sublist List.filter_sublist (IndexCharts.charts_nodup _ _)

def localCount (b : Stage) (q : Nat) := (localCharts b q).length

theorem dilate_count (b : Stage) (d : Nat) (hd : 0 < d) :
    0 < localCount b (pivotProduct b.seed * d^b.rank) := by
  obtain ⟨hn, he⟩ := scale_chart hd b.seed b.normal
  exact List.length_pos_of_mem ((local_mem b _ _).mpr ⟨hn, he, b.scaled d hd⟩)

def dimension : List Stage → Nat
  | [] => 0
  | b::bs => b.rank + dimension bs

def block (a : Previous) (b : Stage) (t : Nat) : Block :=
  nextBlock a.det b.det a.rank b.rank (localCount b) t

def blocks : Previous → List Stage → List Block
  | _, [] => []
  | a, b::bs => block a b (dimension bs) :: blocks b.toPrevious bs

def steps : Previous → List Stage → List ArithmeticFlagControl.Step
  | _, [] => []
  | a, b::bs => asStep (block a b (dimension bs)) (next_lower _ _ _ _ _ _) ::
      steps b.toPrevious bs

theorem bridge (a : Previous) (bs : List Stage) (p : Nat) (qs : List Nat) :
    Feasible (blocks a bs) p qs ↔ ArithmeticFlagControl.Feasible p (steps a bs) qs := by
  induction bs generalizing a p qs with
  | nil => cases qs <;> rfl
  | cons b bs ih =>
    cases qs with
    | nil => rfl
    | cons q qs => exact and_congr_right (fun _ => ih _ _ _)

def lowerIndex (a : Previous) (b : Stage) (p : Nat) :=
  threshold ((p*p*a.det)^b.rank) b.det a.rank

def upperIndex (a : Previous) (b : Stage) (p : Nat) :=
  endpoint (lowerIndex a b p) (pivotProduct b.seed) b.rank

def pick (a : Previous) (b : Stage) (p : Nat) :=
  chooseIndex (fun q => decide (0 < localCount b q))
    (lowerIndex a b p) (pivotProduct b.seed) b.rank

/-- The arithmetic scan finds the least feasible index, including in
the presence of holes, between the strict cutoff and the scaled witness. -/
theorem pick_spec (a : Previous) (b : Stage) (p t : Nat) :
    let g := pick a b p
    lowerIndex a b p ≤ g ∧ g ≤ upperIndex a b p ∧
      admissible (block a b t) p g ∧
      ∀ q, admissible (block a b t) p q → g ≤ q := by
  obtain ⟨hh,hiff⟩ := threshold_spec (T := (p*p*a.det)^b.rank) b.det_pos a.positive
  obtain ⟨hl,hu,hc,hm⟩ := scaled_search (test := fun q => decide (0 < localCount b q))
    hh (IndexCharts.pivot_pos _ b.normal) b.positive
    (fun d hd => decide_eq_true (dilate_count b d hd))
  obtain ⟨hp,hv⟩ := (hiff _).mp hl
  refine ⟨hl, hu, ⟨hp,hv,of_decide_eq_true hc⟩, ?_⟩
  intro q hq
  exact hm q ((hiff q).mpr ⟨hq.1,hq.2.1⟩) (decide_eq_true hq.2.2)

def solve : Previous → List Stage → Nat → List Nat
  | _, [], _ => []
  | a, b::bs, p =>
    let q := pick a b p
    q :: solve b.toPrevious bs q

theorem solve_greedy (a : Previous) (bs : List Stage) (p : Nat) :
    ArithmeticFlagControl.Greedy p (steps a bs) (solve a bs p) := by
  induction bs generalizing a p with
  | nil => trivial
  | cons b bs ih =>
    have h := (pick_spec a b p (dimension bs)).2.2
    exact ⟨h.1,h.2,ih _ _⟩

/-- Componentwise optimality, strictness at equal products and the count
of minimizers for the *computed* tuple, for every starting threshold. -/
theorem solve_spec (a : Previous) (bs : List Stage) (p : Nat) :
    let gs := solve a bs p
    let B := blocks a bs
    Feasible B p gs ∧
    (∀ qs, Feasible B p qs →
      ArithmeticFlagControl.PositiveLE gs qs ∧ productTerms gs ≤ productTerms qs ∧
      (productTerms gs = productTerms qs ↔ gs = qs)) ∧
    count B p (productTerms gs) = weight B gs := by
  have hg := solve_greedy a bs p
  refine ⟨(bridge a bs p _).mpr (ArithmeticFlagControl.greedy_feasible _ _ _ hg), ?_,
    minimum_count _ _ (bridge a bs) p _ hg⟩
  intro qs hq
  have h := ArithmeticFlagControl.greedy_dominates _ p p _ _ (Nat.le_refl p)
    ((bridge a bs p qs).mp hq) hg
  exact ⟨h,(ArithmeticFlagControl.ordered_product _ _ h).2.2⟩

end BoundedFlagSearch
