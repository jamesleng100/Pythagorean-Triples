import Pythagorean.Averages

/-!
# From two-point relative mixing to conditional stability

Shift the first argument to the identity. The remaining two base tests cut
out a base-measurable set. The integral on this set is bounded by the L¹
norm of one conditional pair correlation at the actual Pythagorean ratio.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set Filter
open scoped Topology

variable {V ι : Type*} {W : MeasurableSpace V} [m : MeasurableSpace V]
  {ν : Measure V} {S : Action ν}

namespace Action

def equiv (S : Action ν) (q : D) : V ≃ᵐ V where
  toFun := S.T q
  invFun := S.T q⁻¹
  left_inv := fun x => by rw [← S.mul, inv_mul_cancel, S.one]
  right_inv := fun x => by rw [← S.mul, mul_inv_cancel, S.one]
  measurable_toFun := (S.preserves q).measurable
  measurable_invFun := (S.preserves q⁻¹).measurable

theorem embedding (S : Action ν) (q : D) : MeasurableEmbedding (S.T q) :=
  (S.equiv q).measurableEmbedding

def Invariant (S : Action ν) (W : MeasurableSpace V) : Prop :=
  letI : MeasurableSpace V := m
  ∀ q A, MeasurableSet[W] A → MeasurableSet[W] (S.T q ⁻¹' A)

end Action

def ratio (j : Param → ℕ) (p : Param) : D := posNat (j p) / posNat p.first

theorem ratio_cancel (S : Action ν) (j : Param → ℕ) (p : Param) (x : V) :
    S.T (ratio j p) (S.T (posNat p.first) x) = S.T (posNat (j p)) x := by
  rw [← S.mul, ratio, div_mul_cancel]

def pairTest (S : Action ν) (A : Set V) (f : V → ℝ) (q : D) : V → ℝ :=
  A.indicator (f ∘ S.T q)

def pairNorm (S : Action ν) (A : Set V) (f : V → ℝ) (q : D)
    (W : MeasurableSpace V) : ℝ :=
  letI : MeasurableSpace V := m
  ∫ x, ‖(ν[pairTest S A f q | W]) x‖ ∂ν

def Centered (ν : Measure V) (W : MeasurableSpace V) (f : V → ℝ) : Prop :=
  ∀ L, MeasurableSet[W] L → (∫ x in L, f x ∂ν) = 0

variable [IsProbabilityMeasure ν]

theorem relative_bound (hW : W ≤ m) (hi : S.Invariant W)
    {A B : Set V} (ha : MeasurableSet A) (hb : MeasurableSet[W] B)
    {f : V → ℝ} (hf : Integrable f ν) (j : Param → ℕ) (p : Param) :
    |∫ v in S.sample p ⁻¹' (A ×ˢ (B ×ˢ B)), f (S.T (posNat (j p)) v) ∂ν| ≤
      pairNorm S A f (ratio j p) W := by
  let L := (S.T (ratio Param.second p) ⁻¹' B) ∩ (S.T (ratio Param.third p) ⁻¹' B)
  have hl : MeasurableSet[W] L := (hi _ _ hb).inter (hi _ _ hb)
  let q := ratio j p
  have hs : S.sample p ⁻¹' (A ×ˢ (B ×ˢ B)) = S.T (posNat p.first) ⁻¹' (L ∩ A) := by
    ext x
    simp only [L, mem_preimage, mem_inter_iff, mem_prod, Action.sample, ratio_cancel]
    tauto
  have he : (fun v => f (S.T (posNat (j p)) v)) =
      (fun v => (f ∘ S.T q) (S.T (posNat p.first) v)) := by
    funext v
    simp [q, ratio_cancel]
  have hpair : Integrable (pairTest S A f q) ν :=
    ((S.preserves q).integrable_comp_of_integrable hf).indicator ha
  rw [hs, he, (S.preserves _).setIntegral_preimage_emb (S.embedding _),
    ← setIntegral_indicator ha]
  change |∫ x in L, (pairTest S A f q) x ∂ν| ≤ _
  rw [← setIntegral_condExp hW hpair hl, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral integrable_condExp.norm
      (Eventually.of_forall fun _ => norm_nonneg _))


/-- The two ratio estimates used for conditional stability. -/
def RatioMixing (S : Action ν) (u : ι → Weights) (F : Filter ι) (W : MeasurableSpace V) : Prop :=
  letI : MeasurableSpace V := m
  ∀ (f : V → ℝ), Integrable f ν → Centered ν W f → ∀ A : Set V, MeasurableSet A →
    ∀ j : Param → ℕ, (j = Param.second ∨ j = Param.third) →
      Tendsto (fun i => (u i).mean fun p => pairNorm S A f (ratio j p) W) F (𝓝 0)

variable {u : ι → Weights} {F : Filter ι} {J : Joining ν}

theorem RatioMixing.zero_limit (h : RatioMixing S u F W) (hW : W ≤ m) (hi : S.Invariant W)
    {A B : Set V} (ha : MeasurableSet A) (hb : MeasurableSet[W] B)
    {f : V → ℝ} (hf : Integrable f ν) (hc : Centered ν W f)
    (j : Param → ℕ) (hj : j = Param.second ∨ j = Param.third) :
    Tendsto (fun i => (u i).mean fun p =>
      ∫ v in S.sample p ⁻¹' (A ×ˢ (B ×ˢ B)), f (S.T (posNat (j p)) v) ∂ν) F (𝓝 0) := by
  refine squeeze_zero_norm (fun i => ?_) (h f hf hc A ha j hj)
  rw [Real.norm_eq_abs]
  exact ((u i).abs_mean _).trans ((u i).mean_mono (relative_bound hW hi ha hb hf j))

theorem WeightedLimit.stable [F.NeBot] (h : WeightedLimit S u F J) (hW : W ≤ m)
    (hi : S.Invariant W) (hm : RatioMixing S u F W) : J.Stable W := by
  intro A B ha hb f g hf hg heq
  have hc : Centered ν W (f - g) := by
    intro L hl
    rw [integral_sub' hf.integrableOn hg.integrableOn, heq L hl, sub_self]
  have h₂ := tendsto_nhds_unique (h.mid ha (hW _ hb) (hW _ hb) (hf.sub hg))
    (hm.zero_limit hW hi ha hb (hf.sub hg) hc Param.second (Or.inl rfl))
  have h₃ := tendsto_nhds_unique (h.last ha (hW _ hb) (hW _ hb) (hf.sub hg))
    (hm.zero_limit hW hi ha hb (hf.sub hg) hc Param.third (Or.inr rfl))
  have hmid (φ : V → ℝ) (hφ : Integrable φ ν) :
      Integrable (fun t => φ (Pythagorean.mid t)) J.law := J.snd.integrable_comp_of_integrable hφ
  have hright (φ : V → ℝ) (hφ : Integrable φ ν) :
      Integrable (fun t => φ (right t)) J.law := J.thd.integrable_comp_of_integrable hφ
  simp only [Pi.sub_apply] at h₂ h₃
  rw [integral_sub (hmid f hf).integrableOn (hmid g hg).integrableOn] at h₂
  rw [integral_sub (hright f hf).integrableOn (hright g hg).integrableOn] at h₃
  exact ⟨sub_eq_zero.mp h₂, sub_eq_zero.mp h₃⟩

end Pythagorean

