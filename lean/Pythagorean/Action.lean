import Pythagorean.Compactness

/-!
# Multiplicative actions and finite shape bounds

A finite obstruction to an avoiding colouring gives a finite list of Euclidean
shapes on which the sum of monochromatic probabilities is at least one,
uniformly over measure preserving actions of the positive rationals.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set
open scoped ENNReal

/-- The multiplicative group of positive rationals. -/
abbrev D := {q : ℚ // 0 < q}

/-- The value at zero plays no role. This makes the map total. -/
def posNat (n : ℕ) : D := if h : 0 < n then ⟨n, by exact_mod_cast h⟩ else 1

@[simp] theorem posNat_val {n : ℕ} (hn : 0 < n) : (posNat n).val = n := by
  simp [posNat, hn]

theorem posNat_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    posNat (m*n) = posNat m * posNat n := by
  apply Subtype.ext
  change (posNat (m*n)).val = (posNat m).val * (posNat n).val
  rw [posNat_val (mul_pos hm hn), posNat_val hm, posNat_val hn, Nat.cast_mul]

/-- An everywhere-defined probability preserving action. -/
structure Action {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  T : D → X → X
  one : ∀ x, T 1 x = x
  mul : ∀ a b x, T (a*b) x = T a (T b x)
  preserves : ∀ a, MeasurePreserving (T a) μ μ

namespace Action

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (S : Action μ)
  {r : ℕ} (C : X → Fin r)

def orbit (x : X) (n : ℕ) := C (S.T (posNat n) x)

def hit (p : Param) : Set X := {x | Same (S.orbit C x) p.first p.second p.third}

theorem measurable_hit (hC : Measurable C) (p : Param) : MeasurableSet (S.hit C p) := by
  have ho (n : ℕ) : Measurable fun x => S.orbit C x n :=
    hC.comp (S.preserves (posNat n)).measurable
  exact (measurableSet_eq_fun (ho _) (ho _)).inter (measurableSet_eq_fun (ho _) (ho _))

/-- Rational rescaling transfers an arbitrary positive triple to a parametrized one. -/
theorem rescale {x y z : ℕ} (h : Triple x y z) {p : Param} {k : ℕ}
    (hk : 0 < k) (ha : p.first = k*x) (hb : p.second = k*y) (hc : p.third = k*z) (w : X) :
    Same (S.orbit C w) x y z ↔ S.T (posNat k)⁻¹ w ∈ S.hit C p := by
  have shift (n : ℕ) (hn : 0 < n) :
      S.orbit C (S.T (posNat k)⁻¹ w) (k*n) = S.orbit C w n := by
    unfold orbit
    rw [← S.mul, posNat_mul hk hn, mul_comm (posNat k), mul_inv_cancel_right]
  simp only [hit, mem_ofPred_eq, Same, ha, hb, hc, shift x h.1, shift y h.2.1,
    shift z h.2.2.1]

end Action

abbrev PositiveTriple := {t : ℕ × ℕ × ℕ // Triple t.1 t.2.1 t.2.2}

/-- The same finite list works on every probability space. Repetitions are allowed. -/
def UniformShapes (r : ℕ) : Prop :=
  ∃ (s : Finset PositiveTriple) (p : PositiveTriple → Param),
    ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (S : Action μ) (C : X → Fin r), Measurable C →
        1 ≤ ∑ t ∈ s, μ (S.hit C (p t))

/-- We need the existence of a single positive integral, with no averaging hypotheses. -/
def Recurrence (r : ℕ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Action μ) (C : X → Fin r), Measurable C →
      ∃ p : Param, 0 < μ (S.hit C p)

theorem uniformShapes_of_colouring {r : ℕ} (h : ∀ c : ℕ → Fin r, HasTriple c) :
    UniformShapes r := by
  classical
  obtain ⟨s, hs⟩ := (finite_obstruction_iff r).mpr h
  have ht (t : PositiveTriple) := Triple.parametrize t.property
  choose p k hk ha hb hc using ht
  refine ⟨s, p, ?_⟩
  intro X mX μ hμ S C hC
  let A (t : PositiveTriple) := S.T (posNat (k t))⁻¹ ⁻¹' S.hit C (p t)
  have cover : univ ⊆ ⋃ t ∈ s, A t := by
    intro w _
    obtain ⟨t, ht', hw⟩ := hs (S.orbit C w)
    exact mem_iUnion₂.mpr ⟨t, ht', (S.rescale C t.property
      (hk t) (ha t) (hb t) (hc t) w).mp hw⟩
  calc
    1 = μ univ := measure_univ.symm
    _ ≤ μ (⋃ t ∈ s, A t) := measure_mono cover
    _ ≤ ∑ t ∈ s, μ (A t) := measure_biUnion_finset_le s A
    _ = _ := Finset.sum_congr rfl fun t _ =>
      (S.preserves _).measure_preimage (S.measurable_hit C hC (p t)).nullMeasurableSet

theorem UniformShapes.recurrence {r : ℕ} (h : UniformShapes r) : Recurrence r := by
  obtain ⟨s, p, h⟩ := h
  intro X _ μ _ S C hC
  by_contra! he
  have hz (t : PositiveTriple) : μ (S.hit C (p t)) = 0 := nonpos_iff_eq_zero.mp (he _)
  have ht := h μ S C hC
  simp [hz] at ht

end Pythagorean

