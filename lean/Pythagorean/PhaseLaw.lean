import Pythagorean.Induced
import Pythagorean.LabelGroup

/-!
# The square multipliers from the pullback and product laws on lines
-/

noncomputable section

namespace Pythagorean.Labels

open MeasureTheory Set Filter

variable {Y A H G Λ : Type} [AddCommGroup A] [Countable A] [a : MeasurableSpace A]
  [MeasurableSingletonClass A] [Group H] [CommGroup G] [b : MeasurableSpace G]
  [MeasurableMul₂ G] {U : MeasurableSpace Y} [m : MeasurableSpace Y]
  {μ : Measure Y} {T : Action μ} {R : H →* AddAut A} {h : D → Y → H}
  {F : A → Y → G}

/-- Lines multiply modulo a phase on the base, and the pullback of a line
    is a line with a specified label and another base multiplier. -/
structure LineLaw (T : Action μ) (R : H →* AddAut A) (h : D → Y → H)
    (F : A → Y → G) (U : MeasurableSpace Y) where
  prod : A → A → Y → G
  twist : D → A → Y → G
  measurable : MeasurableSpace.comap (fun y z => F z y) inferInstance ≤ m
  prod_meas : ∀ x z, Measurable[U,b] (prod x z)
  twist_meas : ∀ q z, Measurable[U,b] (twist q z)
  label_meas : ∀ q z, Measurable[U,a] (fun y => R (h q y) z)
  add : letI : MeasurableSpace Y := m
        ∀ᵐ y ∂μ, ∀ x z, F (x+z) y = prod x z y * (F x y * F z y)
  pull : letI : MeasurableSpace Y := m
         ∀ q, ∀ᵐ y ∂μ, ∀ z, F z (T.T q y) = twist q z y * F (R (h q y) z) y

namespace LineLaw

omit [Countable A] [MeasurableSingletonClass A] [MeasurableMul₂ G] in
theorem entry (l : LineLaw T R h F U) (z : A) : Measurable (F z) :=
  (measurable_pi_apply z).comp (Measurable.of_comap_le l.measurable)

def multiplier (l : LineLaw T R h F U) (z : A) : ℕ → Y → G
  | 0 => fun _ => 1
  | 1 => fun _ => 1
  | n+2 => fun y => l.prod ((n+1) • z) z y * multiplier l z (n+1) y

omit [Countable A] [MeasurableSingletonClass A] in
theorem multiplier_meas (l : LineLaw T R h F U) (z : A) (n : ℕ) :
    Measurable[U,b] (l.multiplier z n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    cases n with
    | zero => exact measurable_const
    | succ n => exact (l.prod_meas _ _).mul ih

omit [Countable A] [MeasurableSingletonClass A] [MeasurableMul₂ G] in
theorem powers (l : LineLaw T R h F U) :
    ∀ᵐ y ∂μ, ∀ z, ∀ k : ℕ, 0 < k → F (k • z) y = l.multiplier z k y * F z y ^ k := by
  filter_upwards [l.add] with y hy z k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [multiplier]
    | succ k =>
      rw [succ_nsmul,hy,ih (Nat.succ_pos _),pow_succ (F z y) (k+1),multiplier]
      ac_rfl

def arrival (R : H →* AddAut A) (h : D → Y → H) (n : ℕ) (z : A) (y : Y) : A :=
  (n^2) • (R (h (posNat n) y)).symm z

omit [MeasurableMul₂ G] in
theorem arrival_meas (l : LineLaw T R h F U) (n : ℕ) (z : A) :
    Measurable[U,a] (arrival R h n z) := by
  have hm := l.label_meas
  let _ : MeasurableSpace Y := U
  have he : Measurable (fun y => (R (h (posNat n) y)).symm z) := by
    apply measurable_to_countable'
    intro i
    have heq : (fun y => (R (h (posNat n) y)).symm z) ⁻¹' {i} =
        {y | z = R (h (posNat n) y) i} := by
      ext y
      simp only [mem_preimage,mem_singleton_iff,mem_ofPred_eq,AddEquiv.symm_apply_eq]
    rw [heq]
    exact measurableSet_eq_fun measurable_const (hm _ _)
  exact (measurable_of_countable (fun t : A => (n^2) • t)).comp he

def normalizedTwist (l : LineLaw T R h F U) (n : ℕ) (z : A) (y : Y) : G :=
  l.twist (posNat n) (arrival R h n z y) y * l.multiplier z (n^2) y

theorem twist_measurable (l : LineLaw T R h F U) (n : ℕ) (z : A) :
    Measurable[U,b] (l.normalizedTwist n z) := by
  have ha := l.arrival_meas n z
  have ht := l.twist_meas (posNat n)
  have hm := l.multiplier_meas z (n^2)
  let _ : MeasurableSpace Y := U
  exact (measurable_lookup ha ht).mul hm

omit [Countable A] [MeasurableSingletonClass A] [MeasurableMul₂ G] in
theorem normalized_law (l : LineLaw T R h F U) (n : ℕ) (hn : 0 < n) :
    ∀ᵐ y ∂μ, ∀ z, F (arrival R h n z y) (T.T (posNat n) y) =
      l.normalizedTwist n z y * F z y ^ (n^2) := by
  filter_upwards [l.pull (posNat n),l.powers] with y hp ha z
  rw [hp, normalizedTwist, arrival, map_nsmul,AddEquiv.apply_symm_apply,ha z _ (by positivity),
    mul_assoc]

end LineLaw

end Pythagorean.Labels
