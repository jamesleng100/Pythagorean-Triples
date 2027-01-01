import Pythagorean.CrossRay

/-!
# A scalar rectangle from a joint eigenvector

The two opposite images are proportional with equal norm. Their
parameters are independent, so they lie on one fixed line.
No spectral decomposition of the opposite corner is needed.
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


variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [StandardBorelSpace X]
  {σ : Measure Ω} [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
  {x y c d : Ω → X}

open Components Lines

theorem common_line {r s : X → H}
    (h : ∀ᵐ y ∂ν, ∀ᵐ d ∂ρ, UnitMultiple (r y) (s d))
    (hn : ∀ᵐ y ∂ν, r y ≠ 0) :
    ∃ v : H, v ≠ 0 ∧ (∀ᵐ y ∂ν, UnitMultiple (r y) v) ∧
      ∀ᵐ d ∂ρ, UnitMultiple (s d) v := by
  obtain ⟨i,hi,hi'⟩ := (h.and hn).exists
  refine ⟨r i,hi',?_,hi.mono fun _ hd => hd.symm⟩
  filter_upwards [h] with j hj
  obtain ⟨k,hj',hk⟩ := (hj.and hi).exists
  exact hj'.trans hk.symm

set_option maxHeartbeats 1200000 in
theorem complete_phases (p : Around σ μ ν κ ρ x y c d)
    (ht : ∀ᵐ t ∂σ, Tile (F (x t)) (G (y t)) (K (c t)) (N (d t)))
    (g : Expansion ν G) (n : Expansion ρ N) (hg : FixedSquare ν G)
    {u : A} {v : B} {w : E} {χ ψ : X → Circle} (hw : w ≠ 0)
    (hf : ∀ᵐ i ∂μ, ((F i)†) u = (χ i : ℂ) • v)
    (hk : ∀ᵐ i ∂κ, ((K i)†) u = (ψ i : ℂ) • w) :
    ∃ θ τ : X → Circle, Measurable θ ∧ Measurable τ ∧
      ∀ᵐ t ∂σ, χ (x t) * τ (d t) = ψ (c t) * θ (y t) := by
  have he : ∀ᵐ t ∂σ, (χ (x t):ℂ) • ((N (d t))†) v =
      (ψ (c t):ℂ) • ((G (y t))†) w := by
    filter_upwards [ht,p.xcd.first.quasiMeasurePreserving.ae hf,
      p.cxy.first.quasiMeasurePreserving.ae hk] with t hh hx hc
    simpa only [hx,hc,map_smul] using hh.opposite u
  have hp : ∀ᵐ z ∂ν.prod ρ, UnitMultiple (((G z.1)†) w) (((N z.2)†) v) :=
    transfer_ae p.yd (he.mono fun _ hh => unit_proportional hh.symm)
  obtain ⟨_,ha,hb⟩ := hg.positive hw
  obtain ⟨r,hr,hr₁,hr₂⟩ := common_line (Measure.ae_ae_of_ae_prod hp)
    (hb.mono fun _ h => norm_pos_iff.mp (h.symm ▸ ha))
  obtain ⟨θ,hθ,h₁⟩ := g.ray hr hr₁
  obtain ⟨τ,hτ,h₂⟩ := n.ray hr hr₂
  refine ⟨θ,τ,hθ,hτ,?_⟩
  filter_upwards [he,p.ycd.first.quasiMeasurePreserving.ae h₁,p.dxy.first.quasiMeasurePreserving.ae h₂]
    with t hh hy hd
  rw [hy,hd,smul_smul,smul_smul] at hh
  apply Subtype.ext
  rw [Circle.coe_mul,Circle.coe_mul]
  exact smul_left_injective ℂ hr hh

variable [SecondCountableTopology A] [SecondCountableTopology B] [SecondCountableTopology E]

theorem joint_relation (p : Around σ μ ν κ ρ x y c d)
    (ht : ∀ᵐ t ∂σ, Tile (F (x t)) (G (y t)) (K (c t)) (N (d t)))
    (a : Expansion μ F) (b : Expansion κ K) (g : Expansion ν G) (n : Expansion ρ N)
    (hf : FixedSquare μ F) (hf' : FixedSquare μ (rev F))
    (hk : FixedSquare κ K) (hk' : FixedSquare κ (rev K)) (hg : FixedSquare ν G)
    {u : A} (hn : u ≠ 0) (hu : Common (a.operators ∪ b.operators) u) :
    ∃ (v : B) (χ ψ θ τ : X → Circle), Measurable χ ∧ Measurable ψ ∧ Measurable θ ∧ Measurable τ ∧
      (∀ᵐ i ∂μ, ((F i)†) u = (χ i:ℂ) • v) ∧
      ∀ᵐ t ∂σ, χ (x t) * τ (d t) = ψ (c t) * θ (y t) := by
  obtain ⟨v,χ,_,hχ,h₁⟩ := a.eigenphase hf hf' hn (fun _ he => hu _ (Or.inl he))
  obtain ⟨w,ψ,hw,hψ,h₂⟩ := b.eigenphase hk hk' hn (fun _ he => hu _ (Or.inr he))
  obtain ⟨θ,τ,hθ,hτ,h₃⟩ := complete_phases p ht g n hg hw h₁ h₂
  exact ⟨v,χ,ψ,θ,τ,hχ,hψ,hθ,hτ,h₁,h₃⟩

end Pythagorean.Cross

