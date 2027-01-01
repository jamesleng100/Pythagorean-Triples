import Pythagorean.CrossSpread

/-!
# Commutation within one direction, with no polar decomposition

Write M for a relative product in the first direction and H for
one in the other direction. With P and R the fixed positive squares,
a coupling gives M R = P H. A second independent first-direction
product commutes with all of P, R and H. Injectivity of R finishes.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {A B E H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X : Type} [MeasurableSpace X]
  {μ ν κ ρ : Measure X} {F : X → B →L[ℂ] A} {G : X → H →L[ℂ] E}
  {K : X → E →L[ℂ] A} {N : X → H →L[ℂ] B}

open Components

theorem commutes_square {L J : B →L[ℂ] A} (hp : rel L L = rel J J) (hl : rel (L†) (L†) = rel (J†) (J†)) :
    Commute (rel L J) (rel L L) := by
  have he (v : B) : (L†) (L v) = (J†) (J v) := by
    simpa only [rel_apply,adjoint_adjoint] using DFunLike.congr_fun hl v
  have h (v : A) : L ((L†) v) = J ((J†) v) := DFunLike.congr_fun hp v
  apply ContinuousLinearMap.ext
  intro v
  change L ((J†) (L ((L†) v))) = L ((L†) (L ((J†) v)))
  rw [h,he]

theorem cancel_square {M L P R D : A →L[ℂ] A} (hi : ∀ v, R v = 0 → v = 0)
    (hm : Commute M R) (hl : Commute L R) (hp : Commute M P) (hd : Commute M D)
    (he : L * R = P * D) : Commute M L := by
  have hh : R * (M * L) = R * (L * M) := by
    calc
      _ = M * (L * R) := by rw [← mul_assoc,hm.symm.eq,mul_assoc,hl.symm.eq]
      _ = (L * R) * M := by rw [he,(hp.mul_right hd).eq]
      _ = _ := by rw [hl.eq,mul_assoc]
  apply ContinuousLinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply hi
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun hh v)

variable [StandardBorelSpace X] [IsProbabilityMeasure κ]

theorem same_direction (h : IndependentPairs μ ν κ ρ F G K N) (h' : SharedPair μ κ F G K N)
    {P R : A →L[ℂ] A} {Q : B →L[ℂ] B} (hi : ∀ v, R v = 0 → v = 0)
    (hf : ∀ᵐ x ∂μ, rel (F x) (F x) = P) (hq : ∀ᵐ x ∂μ, rel ((F x)†) ((F x)†) = Q)
    (hk : ∀ᵐ c ∂κ, rel (K c) (K c) = R) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, Commute (rel (F x) (F y)) (rel (F u) (F v)) := by
  have hR : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Commute (rel (F x) (F y)) R := by
    filter_upwards [h.diagonal] with x hx
    filter_upwards [hx] with y hy
    obtain ⟨c,hc,hk'⟩ := (hy.and hk).exists
    rwa [← hk']
  obtain ⟨s,hs⟩ := h'.relate hf hk
  filter_upwards [h.mixed,hR,hf,hq] with x hx hxR hxP hxQ
  filter_upwards [hx,hxR,hq,hf] with y hy hyR hyQ hyP
  have hP : Commute (rel (F x) (F y)) P := by
    rw [← hxP]
    exact commutes_square (hxP.trans hyP.symm) (hxQ.trans hyQ.symm)
  refine transfer_ae s.fst ?_
  filter_upwards [s.snd.quasiMeasurePreserving.ae hy,s.fst.quasiMeasurePreserving.ae hR,hs]
    with p ha hb hc
  refine transfer_ae s.fst ?_
  filter_upwards [s.snd.quasiMeasurePreserving.ae ha,s.fst.quasiMeasurePreserving.ae hb,hc]
    with q ha' hb' hc'
  exact cancel_square hi hyR hb' hP ha' hc'

end Pythagorean.Cross

