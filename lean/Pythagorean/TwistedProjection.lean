import Pythagorean.JointProjection
import Pythagorean.TwistedEnergy

/-!
# Transferring a twisted projection through a real pairing

For a projected vector g we know its correlations from pairings of
the original vector against g. Only the real coordinate of the twisted
limit is needed to detect its squared norm.
-/

noncomputable section

namespace Pythagorean.Joint

open Filter Sieve Successive Spectrum Spectrum.Twisted
open scoped Topology InnerProductSpace

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (S : Spectrum.Unitary V) (γ : D →* Circle)

theorem twisted_fst (q : D) (v : V) :
    ((S.twist γ).T q (embed v)).fst = (γ q:ℂ).re • S.T q v := by
  change (Twisted.turn (γ q) (S.pairMap q (embed v))).fst = _
  simp [Twisted.turn,Unitary.pairMap,embed]

theorem twisted_average (w : Weights) (r : Param → D) (v : V) :
    ((S.twist γ).avg w r (embed v)).fst =
      ∑ p ∈ w.shapes, (w.mass p).toReal • ((γ (r p):ℂ).re • S.T (r p) v) := by
  change (WithLp.fstₗ 2 ℝ V V) ((S.twist γ).avg w r (embed v)) = _
  simp only [Unitary.avg,Polynomial.average,Polynomial.apply,map_sum,map_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact congrArg ((w.mass p).toReal • ·) (twisted_fst S γ (r p) v)

variable {S γ} {v : V} {u : Double V} {U : Spectrum.Unitary W} {g : W}

theorem twisted_real_limit
    (hu : Tendsto (fun i => (S.twist γ).avg (weights i) legTwo (embed v)) five (𝓝 u)) :
    Tendsto (fun i => ((S.twist γ).avg (weights i) legTwo (embed v)).fst) five (𝓝 u.fst) :=
  ((WithLp.fstL 2 ℝ V V).continuous.tendsto u).comp hu

theorem twisted_orthogonal [CompleteSpace V] (hs : Cube.Structure)
    (hv : Tendsto (fun i => S.avg (weights i) legOne v) five (𝓝 0))
    (hu : Tendsto (fun i => (S.twist γ).avg (weights i) legTwo (embed v)) five (𝓝 u)) :
    Tendsto (fun i => S.avg (weights i) legOne u.fst) five (𝓝 0) := by
  refine haar_orthogonal (first_haar hs) fun w hw => ?_
  have he := (Unitary.fixed_of_invariant hw).inner hv
  rw [inner_zero_left] at he
  have ht (q) : ⟪S.T q v,w⟫_ℝ = 0 :=
    calc
      _ = ⟪S.T q v,S.T q w⟫_ℝ := by rw [hw]
      _ = 0 := ((S.T q).inner_map_map v w).trans he.symm
  have hh := (twisted_real_limit hu).inner (𝕜 := ℝ) (tendsto_const_nhds (x := w))
  refine tendsto_nhds_unique hh ?_
  simp only [twisted_average,sum_inner,real_inner_smul_left,ht,mul_zero,Finset.sum_const_zero]
  exact tendsto_const_nhds

theorem twisted_transfer [CompleteSpace V] [CompleteSpace W] (h : ScalarLimit weights five legTwo)
    (P : V →ₗᵢ[ℝ] W) (hc : ∀ q, ⟪U.T q g,g⟫_ℝ = ⟪P (S.T q v),g⟫_ℝ)
    (hz : ∀ (γ : D →* Circle) (u : Double V),
      Tendsto (fun i => (S.twist γ).avg (weights i) legTwo (embed v)) five (𝓝 u) →
      ⟪P u.fst,g⟫_ℝ = 0) : U.DiffuseAlong weights five legTwo g := by
  intro χ
  obtain ⟨u,hu⟩ := (S.twist χ).strong_limit h (embed v)
  obtain ⟨z,hz'⟩ := (U.twist χ).strong_limit h (embed g)
  have hp := ((P.continuous.tendsto _).comp (twisted_real_limit hu)).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := g))
  rw [hz χ u hu] at hp
  have he : ⟪z,embed g⟫_ℝ = 0 := by
    apply tendsto_nhds_unique (hz'.inner (𝕜 := ℝ) (tendsto_const_nhds (x := embed g)))
    refine hp.congr' (Eventually.of_forall fun i => ?_)
    rw [Function.comp_apply,twisted_average,(U.twist χ).inner_avg]
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,Weights.mean]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hr : ∀ y : Double W, ⟪y,embed g⟫_ℝ = ⟪y.fst,g⟫_ℝ := by
      intro y
      simp [WithLp.prod_inner_apply,embed]
    rw [hr,twisted_fst,real_inner_smul_left,hc]
  have hx := ((U.twist χ).fixed_limit h hz').inner hz'
  rw [real_inner_self_eq_norm_sq,real_inner_comm,he] at hx
  have : z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  exact this ▸ hz'

end Pythagorean.Joint

