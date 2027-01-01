import Pythagorean.DriftProjection
import Pythagorean.SignalCentered

/-!
# Every residue class has a mean independent of the interval length

We apply the scalar mean theorem directly to the phase with its
logarithmic drift removed. The finite twists have zero projected
frequency. This works for nonunit residue classes as well.
-/

noncomputable section

namespace Pythagorean.Drift.Projection

open Sieve Filter Concentration Signal Cube Spectrum
open scoped Topology Classical

variable {ι : Type} {Q : ℕ} [NeZero Q] {d : PrimeScale.Data ι Circle} {χ : Phase}

theorem twist_constant (A : Projection) (hd : Coherent d χ) (hχ : A.get χ = 0)
    (ξ : (ZMod Q)ˣ →* Circle) (a : ℕ) :
    ∃ c : ℂ, ∀ t : ℝ, Tendsto (twistSum d ξ a t) d.P (𝓝 c) := by
  obtain ⟨B,hB,hp⟩ := hd
  obtain ⟨j,hj⟩ := exists_unit_lift Q
  have hQ : 0 < Q := NeZero.pos _
  let g := ξ.comp j
  let v := fun i n => (d.η i (posNat n):ℂ) * unitWave ξ a n
  let bad := B ∪ {p | p ≤ Q}
  have hb : Sparse bad := by
    refine hB.union ?_
    intro ε he
    refine ⟨Q,fun s hs => ?_⟩
    have ht : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hm =>
      (hs p hm).2.2.not_ge (hs p hm).2.1
    simpa [ht] using he
  let D' : Signal.Data ι :=
    { P := d.P
      N := d.N
      positive := d.positive
      unbounded := d.unbounded
      η := fun i => d.η i * g
      χ := χ * g
      bad := bad
      sparse := hb
      v := v
      small := fun i n => by
        unfold v
        rw [norm_mul,Circle.norm_coe,one_mul]
        exact unitWave_bound _ _ _
      mult := fun p hpr hg i n hpos => by
        have hu := hpr.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt hQ (lt_of_not_ge (fun h => hg (Or.inr h))))
        dsimp only [v,g]
        rw [posNat_mul hpr.pos hpos,map_mul,MonoidHom.mul_apply,MonoidHom.comp_apply,
          Circle.coe_mul,Circle.coe_mul,unitWave_mul ξ a n p _ (hj p hpr.pos hu)]
        ring
      phase := fun p hpr hg => by
        simpa only [MonoidHom.mul_apply,Circle.coe_mul] using
          (hp p hpr (fun h => hg (Or.inl h))).mul_const (g (posNat p):ℂ) }
  have hzero : A.get D'.χ = 0 := by
    change A.get (χ * ξ.comp j) = 0
    rw [A.mul,A.unit,hχ,add_zero]
  refine ⟨D'.value 0,fun t => ?_⟩
  have hh := D'.converges t
  rw [A.constant D' hzero t] at hh
  exact hh

theorem residue_limit (A : Projection) (hd : Coherent d χ) (hχ : A.get χ = 0)
    (a : Fin Q) : ∃ c : ℂ, ∀ t : ℝ, Tendsto (classSum d Q a t) d.P (𝓝 c) := by
  have : Finite ((ZMod Q)ˣ →* Circle) := finite_dual _
  let _ := Fintype.ofFinite ((ZMod Q)ˣ →* Circle)
  choose c hc using fun ξ : (ZMod Q)ˣ →* Circle => A.twist_constant hd hχ ξ a
  refine ⟨∑ ξ, c ξ,fun t => ?_⟩
  have hh := tendsto_finsetSum Finset.univ (fun ξ _ => hc ξ t)
  exact hh.congr' (Eventually.of_forall fun i => (classSum_expansion a t i).symm)

end Pythagorean.Drift.Projection

