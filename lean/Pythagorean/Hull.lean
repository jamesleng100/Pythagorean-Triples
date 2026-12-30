import Pythagorean.FiniteErrors

/-!
# The part of rationalization needed for one label

The original countable group can contain torsion. A rational lift is
only used for the orbit of the middle label. Its integral subgroup
maps back to the original labels, equivariantly and additively.
-/

noncomputable section

namespace Pythagorean.Labels

open MeasureTheory Set Filter

variable {A H Λ Y G : Type} [AddCommGroup A] [Group H] [Group Λ]
  {σ : H →* Λ} {γ : D → Λ} {R : H →* AddAut A} {v : A}

/-- A sufficient finite-orbit certificate. The target group A need not
    itself carry rational scalar multiplication. -/
structure Hull (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A) (v : A) where
  E : Type
  [add : AddCommGroup E]
  [module : Module ℚ E]
  [countable : Countable E]
  P : H →* (E ≃ₗ[ℚ] E)
  M : AddSubgroup E
  stable : ∀ g, ∀ z ∈ M, (P g).symm z ∈ M
  label : E → A
  clears : ∀ z, ∃ k : ℕ, 0 < k ∧ k • z ∈ M
  injective : Set.InjOn label (M : Set E)
  scalar : ∀ k : ℕ, ∀ z ∈ M, label (k • z) = k • label z
  equivariant : ∀ g, ∀ z ∈ M, label ((P g).symm z) = (R g).symm (label z)
  root : E
  integral : root ∈ M
  projects : label root = v
  finite : ExactFinite σ γ P root

attribute [instance] Hull.add Hull.module Hull.countable

theorem Hull.same_denominator (d : Hull σ γ R v) (x z : d.E) :
    ∃ k : ℕ, 0 < k ∧ k • x ∈ d.M ∧ k • z ∈ d.M := by
  obtain ⟨n,hn,hx⟩ := d.clears x
  obtain ⟨m,hm,hz⟩ := d.clears z
  refine ⟨n*m,mul_pos hn hm,?_,?_⟩
  · rw [mul_comm,mul_smul]
    exact d.M.nsmul_mem hx _
  · rw [mul_smul]
    exact d.M.nsmul_mem hz _

theorem Hull.same_image (d : Hull σ γ R v) (g : H) {x z : d.E} {k : ℕ}
    (hk : 0 < k) (hx : k • x ∈ d.M) (hz : k • z ∈ d.M) :
    d.P g x = z ↔ R g (d.label (k • x)) = d.label (k • z) := by
  have hiff : d.P g x = z ↔ k • x = (d.P g).symm (k • z) := by
    rw [LinearEquiv.eq_symm_apply, map_nsmul]
    refine ⟨fun e => by rw [e],fun e => ?_⟩
    have hq : (k:ℚ) • d.P g x = (k:ℚ) • z := by simpa only [Nat.cast_smul_eq_nsmul] using e
    have hn : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    simpa only [inv_smul_smul₀ hn] using congrArg (fun t => (k:ℚ)⁻¹ • t) hq
  rw [hiff,← AddEquiv.eq_symm_apply,← d.equivariant _ _ hz]
  exact ⟨congrArg d.label,fun e => d.injective hx (d.stable _ _ hz) e⟩

variable {U : MeasurableSpace Y} [m : MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {T : Action μ} {L : Finset H} {h : D → Y → H} [CommGroup G] [b : MeasurableSpace G]

theorem Hull.visible (d : Hull σ γ R v)
    (ht : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y))
    (hu : U ≤ m) (hinv : T.Invariant U) (he : Invariant.JointlyErgodic T.T μ)
    (hm : ∀ q z z', MeasurableSet[U] {y | R (h q y) z = z'})
    (h1 : ∀ᵐ y ∂μ, h 1 y = 1)
    (hmul : ∀ q r, ∀ᵐ y ∂μ, h (q*r) y = h r y * h q (T.T r y))
    {F : A → Y → G} {c : ℕ → A → Y → G}
    (hf : ∀ z, Measurable (F z)) (hc : ∀ n z, Measurable[U,b] (c n z))
    (hlaw : ∀ n : ℕ, 0 < n → ∀ᵐ y ∂μ, ∀ z,
      F ((n^2) • (R (h (posNat n) y)).symm z) (T.T (posNat n) y) =
        c n z y * F z y ^ (n^2)) :
    Visible T (F v) U := by
  let _ : MeasurableSpace d.E := ⊤
  let _ : MeasurableSingletonClass d.E := ⟨fun _ => trivial⟩
  have hm' (q z) : Measurable[U,inferInstance] (fun y => d.P (h q y) z) := by
    let _ : MeasurableSpace Y := U
    apply measurable_to_countable'
    intro z'
    obtain ⟨k,hk,hz,hz'⟩ := d.same_denominator z z'
    have eq : (fun y => d.P (h q y) z) ⁻¹' {z'} =
        {y | R (h q y) (d.label (k • z)) = d.label (k • z')} := by
      ext y
      exact d.same_image _ hk hz hz'
    rw [eq]
    exact hm _ _ _
  rw [← d.projects]
  refine d.finite.visible (F := F ∘ d.label) (c := fun n => c n ∘ d.label)
    ht hu hinv he hm' h1 hmul d.M d.integral d.stable
    (fun z => hf _) (fun n z => hc _ _) ?_
  intro n hn
  filter_upwards [hlaw n hn] with y hy z hz
  simp only [Function.comp_apply]
  rw [d.scalar _ _ (d.stable _ _ hz),d.equivariant _ _ hz]
  exact hy _

end Pythagorean.Labels
