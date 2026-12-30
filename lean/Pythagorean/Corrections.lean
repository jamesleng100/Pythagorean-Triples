import Pythagorean.CyclicHull

/-!
# Undoing finite corrections in the rational orbit

It suffices to bound one selected lift of each corrected value at a
fixed translate of the original vector. All exact lifts are then bounded
by a finite list of left translates and kernel orbits.
-/

noncomputable section

namespace Pythagorean.Labels

open Set

variable {A H Λ E : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  [AddCommGroup E] [Module ℚ E] {σ : H →* Λ} {γ : D → Λ} {R : H →* AddAut A}
  {Q : H →* (E ≃ₗ[ℚ] E)} {z : A}

def FiniteKernelOnQ (σ : H →* Λ) (Q : H →* (E ≃ₗ[ℚ] E)) : Prop :=
  ∀ v : E, ∃ B : Finset E, ∀ g, σ g = 1 → Q g v ∈ B

theorem SmallKernel.integral (hk : SmallKernel σ R) (z : A) (v : cyclic R z) :
    ∃ B : Finset (cyclic R z), ∀ g, σ g = 1 → cyclicAction R z g v ∈ B := by
  classical
  obtain ⟨X,hX⟩ := hk v.val
  have hf : {w : cyclic R z | w.val ∈ X}.Finite := by
    exact X.finite_toSet.preimage (Subtype.val_injective.injOn)
  exact ⟨hf.toFinset, fun g hg => hf.mem_toFinset.mpr (hX g hg)⟩

theorem SmallKernel.rational (hk : SmallKernel σ R) (z : A) :
    FiniteKernelOnQ σ (actionQ R z) := by
  classical
  intro v
  obtain ⟨n,hn,a,ha⟩ := embedQ_clears v
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨X,hX⟩ := hk.integral z a
  refine ⟨X.image (fun b => (n:ℚ)⁻¹ • intoQ R z b),?_⟩
  intro g hg
  refine Finset.mem_image.mpr ⟨_,hX g hg,?_⟩
  change (n:ℚ)⁻¹ • intoQ R z (cyclicAction R z g a) = _
  change n • v = intoQ R z a at ha
  rw [← actionQ_integral,← ha, map_nsmul,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ hn']

def SelectedFinite (σ : H →* Λ) (γ : D → Λ) (Q : H →* (E ≃ₗ[ℚ] E)) (v : E) : Prop :=
  ∃ (d : H) (L : Finset H) (X : Finset E), ∀ q, ∃ g,
    Near σ γ L q g ∧ (q.val^2)⁻¹ • Q g (Q d v) ∈ X

theorem SelectedFinite.exactFinite {v : E} (h : SelectedFinite σ γ Q v)
    (hk : FiniteKernelOnQ σ Q) : ExactFinite σ γ Q v := by
  classical
  obtain ⟨d,L,X,hX⟩ := h
  choose B hB using hk
  let f := fun e : H => fun a : E => Q (e*d)⁻¹ a
  refine ⟨L.biUnion fun e => (X.biUnion B).image (f e),?_⟩
  intro q j hj
  obtain ⟨g,⟨e,he,hg⟩,hx⟩ := hX q
  let k := (e*d)*j*(g*d)⁻¹
  have h₀ : σ k = 1 := by
    unfold k
    rw [map_mul,map_inv,map_mul,map_mul,map_mul,hg,hj,
      show σ e * σ d * γ q = σ e * γ q * σ d by ac_rfl,mul_inv_cancel]
  refine Finset.mem_biUnion.mpr ⟨e,he, Finset.mem_image.mpr ⟨_,
    Finset.mem_biUnion.mpr ⟨_,hx,hB _ k h₀⟩,?_⟩⟩
  unfold f
  rw [map_smul,map_smul]
  change (q.val^2)⁻¹ • (Q (e*d)⁻¹ * Q k * (Q g * Q d)) v = _
  rw [← map_mul,← map_mul,← map_mul]
  have hk' : (e*d)⁻¹*k*(g*d) = j := by
    unfold k
    rw [mul_assoc (e*d)⁻¹,inv_mul_cancel_right,inv_mul_cancel_left]
  rw [hk']

theorem SelectedFinite.rational (hk : SmallKernel σ R)
    (h : SelectedFinite σ γ (actionQ R z) (intoQ R z (baseLabel R z))) :
    RationalFinite σ γ R z :=
  h.exactFinite (hk.rational z)

end Pythagorean.Labels
