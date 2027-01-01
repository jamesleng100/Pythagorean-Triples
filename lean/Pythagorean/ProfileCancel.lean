import Pythagorean.ProfilePredict
import Pythagorean.LocalDefect

/-!
# A phase with vanishing residue means survives arbitrary periodic division
-/

noncomputable section

namespace Pythagorean.Profiles

open Gaussian Principal Residues Pythagorean.Cube Finset Filter Sieve
open scoped Classical Topology

variable {L : Eight → Lattice} {G : Type} [CommGroup G] {Q : ℕ} {ι : Type}
    {P : Ultrafilter ι} {N : ι → ℕ}

def quotient (U : D →* G) (S : ZMod Q → G) (n : ℕ) := U (posNat n) / S n

theorem quotient_law (U : D →* G) (S : ZMod Q → G) (ψ : G →* Circle) (n : ℕ) :
    intLaw n (quotient U S) ψ =
      weightedInt n (ψ.comp U) (fun a => (ψ ((S a)⁻¹):ℂ)) := by
  simp only [intLaw,coefficient,quotient,div_eq_mul_inv,map_mul,Circle.coe_mul,
    weightedInt,MonoidHom.comp_apply]
  exact congrArg cmean (funext fun _ => mul_comm _ _)

theorem quotient_bound (L : Eight → Lattice) (r : Plane Q) (n : ℕ)
    (U : D →* G) (S : ZMod Q → G) (ψ : Eight → G →* Circle) :
    ‖corrLaw L r n (quotient U S) ψ‖ = ‖Pythagorean.Cube.total L r n (fun i => (ψ i).comp U)‖ := by
  let a := ∏ i, (ψ i ((S (project Q (L i) r))⁻¹):ℂ)
  have he : corrLaw L r n (quotient U S) ψ =
      a * Pythagorean.Cube.total L r n (fun i => (ψ i).comp U) := by
    rw [corrLaw,Pythagorean.Cube.total,cellSum,← mul_div_assoc,mul_sum]
    refine congrArg (· / (scale n:ℂ)) (sum_congr rfl fun z hz => ?_)
    obtain ⟨hs,hr⟩ := mem_filter.mp hz
    rw [mul_comm]
    unfold a
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [quotient,line_cast Q hs,hr,div_eq_mul_inv,map_mul,Circle.coe_mul]
    rfl
  have ha : ‖a‖ = 1 := by simp [a,norm_prod,Circle.norm_coe]
  rw [he,norm_mul,ha,one_mul]

theorem flat_interval [NeZero Q] (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    {χ : ι → D →* Circle} (hf : Signal.Flat (planeData P N hn ht χ) 0)
    (w : ι → ZMod Q → ℂ) (hw : ∀ k a, ‖w k a‖ ≤ 1) :
    Tendsto (fun k => weightedInt (N k) (χ k) (w k)) P (𝓝 0) := by
  have he (a : ZMod Q) : Tendsto (fun k => Signal.average (↑(2*N k:ℕ))
      (byResidue (χ k) Q a.val)) P (𝓝 0) := by
    have hu := hf.classes Q ⟨a.val,ZMod.val_lt _⟩ 0
    unfold Signal.classSum at hu
    simpa only [PrimeScale.Data.length,planeData,Real.exp_zero,one_mul,zero_div] using hu
  have hh := tendsto_finsetSum univ fun a _ => bounded_mul_zero (fun k => hw k a) (he a)
  simpa only [weighted_int_sum,sum_const_zero] using hh

theorem flat_cell (hs : Structure) (hL : Separate L) (r : Plane Q)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (χ : ι → Eight → D →* Circle) (i : Eight)
    (hf : Signal.Flat (planeData P N hn ht (fun k => χ k i)) 0) :
    Tendsto (fun k => Pythagorean.Cube.total L r (N k) (χ k)) P (𝓝 0) := by
  let Y := fun k j => if j = i then (1 : D →* Circle) else χ k j
  have hh := hs.pivot hL r hn ht i χ Y (by intro k j hj; simp [Y,hj])
    (by intro k; simp [Y]) hf
  simpa only [zero_mul,sub_zero] using hh

end Pythagorean.Profiles

