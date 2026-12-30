import Pythagorean.Normalized
import Pythagorean.Detection

/-!
# Finite errors in the quotient transport

The finite-orbit hypothesis concerns exact lifts of the quotient value.
Choosing one representative of each of the finitely many quotient
errors turns the actual normalized images into a finite union of linear
images of that set.
-/

noncomputable section

namespace Pythagorean.Labels

open MeasureTheory Set Filter

variable {H Λ E Y G : Type} [Group H] [Group Λ] [AddCommGroup E] [Module ℚ E]
  {σ : H →* Λ} {γ : D → Λ} {R : H →* (E ≃ₗ[ℚ] E)} {v : E}

/-- All exact lifts, including arbitrary elements of the kernel. -/
def ExactFinite (σ : H →* Λ) (γ : D → Λ) (R : H →* (E ≃ₗ[ℚ] E)) (v : E) : Prop :=
  ∃ B : Finset E, ∀ q g, σ g = γ q → (q.val^2)⁻¹ • R g v ∈ B

def Near (σ : H →* Λ) (γ : D → Λ) (L : Finset H) (q : D) (g : H) : Prop :=
  ∃ e ∈ L, σ g = σ e * γ q

theorem ExactFinite.with_errors (h : ExactFinite σ γ R v) (L : Finset H) :
    ∃ B : Finset E, ∀ q g, Near σ γ L q g → (q.val^2)⁻¹ • R g v ∈ B := by
  classical
  obtain ⟨B,hB⟩ := h
  refine ⟨(L ×ˢ B).image (fun p => R p.1 p.2),?_⟩
  rintro q g ⟨e,he,hg⟩
  have h' : σ (e⁻¹*g) = γ q := by rw [map_mul,map_inv,hg,inv_mul_cancel_left]
  refine Finset.mem_image.mpr ⟨(e,(q.val^2)⁻¹ • R (e⁻¹*g) v),
    Finset.mem_product.mpr ⟨he,hB q _ h'⟩,?_⟩
  change R e ((q.val^2)⁻¹ • R (e⁻¹*g) v) = _
  rw [map_smul]
  have eq : R e (R (e⁻¹*g) v) = R g v := by
    change (R e * R (e⁻¹*g)) v = _
    rw [← map_mul,mul_inv_cancel_left]
  rw [eq]

variable {U : MeasurableSpace Y} [m : MeasurableSpace Y] {μ : Measure Y}
  {T : Action μ} {L : Finset H} {h : D → Y → H}

theorem ExactFinite.orbit (hfin : ExactFinite σ γ R v)
    (ht : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y)) :
    FiniteOrbit μ (forward (fun q y => R (h q y))) v := by
  obtain ⟨B,hB⟩ := hfin.with_errors L
  exact ⟨B,fun q => (ht q).mono fun y hy => hB _ _ hy⟩

variable [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
  [IsProbabilityMeasure μ] [CommGroup G] [b : MeasurableSpace G]

theorem ExactFinite.visible (hfin : ExactFinite σ γ R v)
    (ht : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y))
    (hu : U ≤ m) (hinv : T.Invariant U) (he : Invariant.JointlyErgodic T.T μ)
    (hm : ∀ q z, Measurable[U,inferInstance] (fun y => R (h q y) z))
    (h1 : ∀ᵐ y ∂μ, h 1 y = 1)
    (hmul : ∀ q r, ∀ᵐ y ∂μ, h (q*r) y = h r y * h q (T.T r y))
    (M : AddSubgroup E) (hv : v ∈ M)
    (hM : ∀ g, ∀ z ∈ M, (R g).symm z ∈ M)
    {F : E → Y → G} {c : ℕ → E → Y → G}
    (hf : ∀ z, Measurable (F z)) (hc : ∀ n z, Measurable[U,b] (c n z))
    (hlaw : ∀ n : ℕ, 0 < n → ∀ᵐ y ∂μ, ∀ z ∈ M,
      F ((n^2) • (R (h (posNat n) y)).symm z) (T.T (posNat n) y) = c n z y * F z y ^ (n^2)) :
    Visible T (F v) U := by
  let a := fun q y => R (h q y)
  have ha : Transport T (forward a) U := by
    refine forward_transport hm ?_ ?_
    · filter_upwards [h1] with y hy z
      rw [hy,map_one]
      rfl
    · intro q r
      filter_upwards [hmul q r] with y hy z
      rw [hy,map_mul]
      rfl
  have hi : IntegralLabels μ (forward a) (M : Set E) :=
    forward_integral M (fun _ => Eventually.of_forall fun _ => hM _)
  refine (hfin.orbit ht).extract ha hi hv hu hinv he hf hc ?_
  intro n hn
  filter_upwards [hlaw n hn] with y hy z hz
  rw [forward_integer _ hn]
  exact hy _ hz

end Pythagorean.Labels
