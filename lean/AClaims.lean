import BlockEncoder
import CutScan
import ChoiceRoots
import RootRowSum
import FlagExamples
import ExteriorStage
import RootStabilityMargin

/-!
The twelve arithmetic claims shared by revisions 3 and 4, in manuscript order.
Each declaration uses its published claim key with underscores in place of hyphens.

All coordinates are integral in an adapted basis. A `BoundedFlagSearch.Stage`
supplies a positive rank, positive integer determinant, a Boolean chart test and
a normalized seed whose positive dilates pass. The geometric interpretation of
the test and the construction of these inputs are separate parts of the paper.
-/

open GeneralHermite ChartSubgroups BoundedFlagSearch FlagRealizations
open AgreementLiftCount (Family Realizes meeting ordinary extend splitLift)

/-- §3. Every finite-index subgroup has a unique normal chart with that index. -/
theorem ArithmeticFlagControlResults.hermite_classification
    {n m : Nat} (L : Subgroup n) (h : HasIndex L m) :
    ∃ H : Chart n, Normal H ∧ pivotProduct H = m ∧ subgroup H = L ∧
      ∀ K : Chart n, Normal K → subgroup K = L → K = H := by
  exact ChartSubgroups.classified h

/-- Theorem 3.2, (2). The fiber tests the diagonal blocks. The adjacent
slope comparisons are applied when selecting the tuples to sum over. -/
theorem ArithmeticFlagControlResults.tuple_multiplicity
    (a : Previous) (bs : List Stage) (qs : List Nat) :
    (fiber bs qs).Nodup ∧
    (fiber bs qs).length = WeightedIndexEnumeration.weight (blocks a bs) qs ∧
    ∀ H : FullChart bs, H ∈ fiber bs qs ↔ Normal H ∧ indices bs H = qs ∧ selected bs H := by
  exact ⟨FlagRealizations.fiber_nodup bs qs, FlagRealizations.fiber_length a bs qs,
    FlagRealizations.fiber_mem bs qs⟩

/-- Theorem 3.2. The weighted sum counts distinct subgroups satisfying the
direct chart criterion, including the strict slope comparisons. -/
theorem ArithmeticFlagControlResults.fixed_index_count
    (a : Previous) (bs : List Stage) (p m : Nat) :
    let rs := (family a bs p).subgroups m
    let B := blocks a bs
    rs.Nodup ∧ rs.length = WeightedIndexEnumeration.sumBy
      (WeightedIndexEnumeration.weight B) (WeightedIndexEnumeration.enumerate B p m) ∧
    ∀ L : Subgroup (dimension bs), L ∈ rs ↔ HasIndex L m ∧ Realizes (passes a bs p) L := by
  obtain ⟨hn, hc, hm⟩ := AgreementLiftCount.Family.subgroups_spec (family a bs p) m
  exact ⟨hn, hc.trans ((FlagRealizations.family_count a bs p m).trans
    (WeightedIndexEnumeration.count_exact (blocks a bs) p m)), hm⟩

/-- §4. The uniform factor 4/3 is attained in rank two at k = 1. -/
theorem ArithmeticFlagControlResults.uniform_margin
    (n k : Nat) (hk : 0 < k) (hkn : k < n) :
    4 * (n + 1)^k ≤ 3 * (k + 1)^n ∧
    4 * (2 + 1 : Nat)^1 = 3 * (1 + 1 : Nat)^2 := by
  exact ⟨RootStabilityMargin.uniform_margin n k hk hkn, by decide⟩

/-- Theorem 4.2. The integer comparison for ε = 1/d holds simultaneously
in every proper positive rank. The real form estimates are geometric inputs. -/
theorem ArithmeticFlagControlResults.perturbation_margin
    (n d : Nat) (hd : 16 * n * n ≤ d) :
    ∀ k : Nat, 0 < k → k < n →
      (d + 1)^(2 * k * n) * (n + 1)^k < (d - 1)^(2 * k * n) * (k + 1)^n := by
  intro k hk hkn
  exact RootStabilityMargin.root_perturbation n k d hk hkn hd

/-- Corollary 4.3. The lower cutoff is strict, the scale is least, and
the first admissible index lies in the resulting closed interval. -/
theorem ArithmeticFlagControlResults.scaled_search
    (a : Previous) (b : Stage) (p : Nat) :
    let h := lowerIndex a b p
    let w := pivotProduct b.seed
    let d := ScaledThreshold.multiplier h w b.rank
    let g := pick a b p
    (∀ q : Nat, h ≤ q ↔ 0 < q ∧ (p * p * a.det)^b.rank < (q * q * b.det)^a.rank) ∧
    0 < d ∧ (∀ t : Nat, 0 < t → h ≤ w * t^b.rank → d ≤ t) ∧
    h ≤ g ∧ g ≤ w * d^b.rank ∧ 0 < localCount b g ∧
    (∀ q : Nat, h ≤ q → 0 < localCount b q → g ≤ q) := by
  obtain ⟨hh, ht⟩ := ScaledThreshold.threshold_spec
    (T := (p * p * a.det)^b.rank) b.det_pos a.positive
  obtain ⟨hd, _, _, hleast⟩ := ScaledThreshold.multiplier_spec hh
    (IndexCharts.pivot_pos b.seed b.normal) b.positive
  obtain ⟨hl, hu, hg, hm⟩ := BoundedFlagSearch.pick_spec a b p 0
  refine ⟨?_, hd, hleast, hl, hu, hg.2.2, ?_⟩
  · intro q
    simpa only [lowerIndex, ScaledThreshold.volume, decide_eq_true_eq] using ht q
  · intro q hq hpass
    obtain ⟨hp, hv⟩ := (ht q).mp hq
    exact hm q ⟨hp, hv, hpass⟩

/-- Theorem 5.1 and §10.2. Feasibility, componentwise domination, equality
of tuples at the minimum and the exact number of minimizing charts. -/
theorem ArithmeticFlagControlResults.greedy_arithmetic (bs : List Stage) :
    let X := family start bs 0
    let g := solve start bs 0
    let m := minimumIndex bs
    WeightedIndexEnumeration.Feasible (blocks start bs) 0 g ∧
    0 < X.count m ∧ X.count m = WeightedIndexEnumeration.weight (blocks start bs) g ∧
    ∀ H : FullChart bs, Normal H → passes start bs 0 H →
      ArithmeticFlagControl.PositiveLE g (indices bs H) ∧ m ≤ pivotProduct H ∧
      (m = pivotProduct H ↔ g = indices bs H) := by
  exact ⟨(BoundedFlagSearch.solve_spec start bs 0).1, FlagRealizations.realization_minimum bs⟩

/-- Corollary 5.2. Four unit lines, with the rank-one test always true. -/
theorem ArithmeticFlagControlResults.cubic_four :
    solve start FlagExamples.cubic 0 = [1, 2, 3, 4] ∧
    minimumIndex FlagExamples.cubic = 24 ∧
    (family start FlagExamples.cubic 0).count 24 = 12 ∧
    ∀ H : FullChart FlagExamples.cubic, Normal H → passes start FlagExamples.cubic 0 H →
      24 ≤ pivotProduct H ∧
      (24 = pivotProduct H ↔ [1, 2, 3, 4] = indices FlagExamples.cubic H) := by
  exact ⟨FlagExamples.cubic_tuple, FlagExamples.cubic_index, FlagExamples.cubic_minimum⟩

/-- Proposition 6.1 and §10.2. The finite test uses the supplied validity
predicate, homogeneous squared norms and bounds covering all ties. -/
theorem ArithmeticFlagControlResults.finite_stability_test
    (b : ExteriorStage.Data) (H : Chart b.rank) (hn : Normal H) (strict : Bool) :
    ExteriorStage.test b H strict = true ↔
      ∀ k : Nat, 0 < k → k < b.rank → ∀ w : List Int, b.valid k w = true →
        ExteriorStage.fullDet b.det H ^ k + strict.toNat ≤ b.normSq H k w ^ b.rank := by
  exact ExteriorStage.test_iff b H hn strict

/-- Theorem 7.1. The split lift has the same index and its intersection
with the first k coordinates is precisely the prescribed subgroup. -/
theorem ArithmeticFlagControlResults.split_lift
    {k : Nat} (A : Chart k) (ha : Normal A) (d : Nat) :
    Normal (splitLift A d) ∧ pivotProduct (splitLift A d) = pivotProduct A ∧
    meeting d (subgroup (splitLift A d)) = subgroup A ∧
    ∀ (x : Vec k) (y : Vec d), spans (splitLift A d) (BlockHermiteCounting.joinVec d x y) ↔
      spans A x := by
  obtain ⟨hn, hi, he, hs⟩ := AgreementLiftCount.splitLift_spec A ha d
  exact ⟨hn, hi, (AgreementLiftCount.meeting_chart (d := d) (splitLift A d) hn).trans
    (congrArg subgroup he), hs⟩

/-- Theorem 7.1, (8). X enumerates precisely the normalized kernel charts
satisfying P. The complement of rank d is unrestricted. -/
theorem ArithmeticFlagControlResults.ambient_count
    {k : Nat} {P : Chart k → Prop} (X : Family P) (d m : Nat) :
    let rs := (extend X (ordinary d)).subgroups m
    rs.Nodup ∧ rs.length =
      ((AgreementLiftCount.divisors m).map fun u => X.count u * (ordinary d).count (m / u) * u^d).sum ∧
    ∀ L : Subgroup (k + d), L ∈ rs ↔ HasIndex L m ∧ Realizes P (meeting d L) := by
  exact AgreementLiftCount.ambient_subgroups X d m

/-- Theorem 7.1, (7). The ambient minimum is the computed kernel minimum
and each minimizing kernel subgroup contributes the same factor m^d. -/
theorem ArithmeticFlagControlResults.ambient_minimum (bs : List Stage) (d : Nat) :
    let K := family start bs 0
    let X := extend K (ordinary d)
    let m := minimumIndex bs
    X.count m = K.count m * m^d ∧
    0 < X.count m ∧ ∀ u : Nat, 0 < X.count u → m ≤ u := by
  obtain ⟨he, hp, hm⟩ := FlagRealizations.ambient_optimum bs d
  have hc := (FlagRealizations.realization_minimum bs).2.1
  exact ⟨he.trans (congrArg (fun z => z * minimumIndex bs ^ d) hc.symm), hp, hm⟩

open CategoryEquation

/-- §9.1. A closed prerequisite term is tested by literal equality of states. -/
theorem ArithmeticFlagControlResults.flat_roots {V : Type} {T : State V} (h : Closed T)
    (S : V → Prop) :
    P S - (P S - T) = Z ↔ ∀ u v, T.arrow u v → S v → S u :=
  equation_iff_root h S

/-- §9.2. The executable two-pass scan lists exactly the stages, in order. -/
theorem ArithmeticFlagControlResults.word_scan {V : Type} [BEq V] [Hashable V] [LawfulBEq V]
    (w : Nat → V) (n : Nat) (cover : Covers w n) :
    (CutScan.cuts w n).Pairwise (· < ·) ∧
    ∀ S : V → Prop, P S - (P S - H w n) = Z ↔
      ∃ k ∈ CutScan.cuts w n, S = Letters w k :=
  ⟨CutScan.cuts_increasing w n, CutScan.roots_iff_cuts w n cover⟩

open ChoiceRoots

/-- §9.4. Independent prefix choices are roots of a single equation. -/
theorem ArithmeticFlagControlResults.choice_digits {A : Type}
    (n : A → Nat) (S : Label n → Prop) :
    P S - (P S - graph (link n)) = Z ↔
      ∃ d : (a : A) → Fin (n a + 1),
        (∀ a i, S ⟨a,i⟩ ↔ i.val < (d a).val) ∧
        ∀ e : (a : A) → Fin (n a + 1), (∀ a i, S ⟨a,i⟩ ↔ i.val < (e a).val) → e = d :=
  digits n S

/-- §9.1. Solutions determine precisely the reflexive transitive closure. -/
theorem ArithmeticFlagControlResults.implied_arrows {V : Type} {T : State V}
    (h : Closed T) (u v : V) :
    LatticeFiltration.FiltrationWords.Walk T.arrow u v ↔
      ∀ S, P S - (P S - T) = Z → S v → S u :=
  recover_paths h u v

/-- §9.4. At any positive count a single path indexes actual subgroups,
including the unique empty prefix of a zero-vertex path. -/
theorem ArithmeticFlagControlResults.subgroup_roots {k : Nat} {test : Chart k → Prop}
    (X : Family test) (m n : Nat) (h : X.count m = n+1) :
    ∃ read : Fin (n+1) → Subgroup k,
      (∀ L, HasIndex L m ∧ Realizes test L ↔ ∃ d, read d = L) ∧
      (∀ d e, read d = read e → d = e) ∧
      (∀ S : Fin n → Prop, P S - (P S - graph (step n)) = Z ↔
        ∃ d : Fin (n+1), S = pathPrefix d ∧ ∀ e, S = pathPrefix e → e = d) := by
  obtain ⟨read, mem, inj, spec⟩ := subgroup_code X m n h
  refine ⟨read, mem, inj, fun S => ?_⟩
  rw [spec S]
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨d,rfl,fun e he => prefix_unique e d he.symm⟩
  · rintro ⟨d,hS,_⟩
    exact ⟨d,hS⟩

open BlockEncoder

/-- §9.2. Encoding nonempty disjoint increments gives exactly the prescribed stages. -/
theorem ArithmeticFlagControlResults.block_encoding {V : Type} (a : V) (bs : List (Block V))
    (distinct : (frame bs).Nodup) (cover : ∀ x, x ∈ frame bs) :
    (encode bs).length = (frame bs).length + (bs.filter (fun b => !b.2.isEmpty)).length ∧
    ∀ S : V → Prop, P S - (P S - H (word a (encode bs)) (encode bs).length) = Z ↔
      ∃ r ≤ bs.length, S = (fun x => x ∈ frame (bs.take r)) :=
  ⟨encode_length bs, equation_iff_stage a bs distinct cover⟩
