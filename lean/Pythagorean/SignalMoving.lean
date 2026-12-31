import Pythagorean.SignalTwist
import Pythagorean.SignalResidue

/-!
# Cancellation for triangular arrays after a fixed finite twist
-/

noncomputable section

namespace Pythagorean.Signal

open Sieve Filter Concentration
open scoped Topology

variable {ι : Type} {Q : ℕ} [NeZero Q] {d : PrimeScale.Data ι Circle} {χ : D →* Circle}

def Coherent (d : PrimeScale.Data ι Circle) (χ : D →* Circle) :=
  ∃ B : Set ℕ, Sparse B ∧ ∀ p : ℕ, p.Prime → p ∉ B →
    Tendsto (fun i => (d.η i (posNat p):ℂ)) d.P (𝓝 (χ (posNat p):ℂ))

theorem cancel_test (hd : Coherent d χ)
    (ξ : (ZMod Q)ˣ →* Circle) (a : ℕ)
    (ht : ∀ j : D →* (ZMod Q)ˣ, UnitLift j → ∀ D' : Signal.Data ι,
      D'.χ = χ * ξ.comp j → D'.value 0 = 0) :
    Tendsto (fun i => average (d.N i)
      (fun n => (d.η i (posNat n):ℂ) * unitWave ξ a n)) d.P (𝓝 0) := by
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
  have he := ht j hj D' rfl
  have hl := D'.converges 0
  rw [he] at hl
  refine hl.congr' (Eventually.of_forall fun i => ?_)
  simp only [Data.sample,PrimeScale.Data.length,Real.exp_zero,one_mul,D',v]

theorem twisted_cancel (hd : Coherent d χ) (hn : ¬ Pretends χ)
    (ξ : (ZMod Q)ˣ →* Circle) (a : ℕ) :
    Tendsto (fun i => average (d.N i)
      (fun n => (d.η i (posNat n):ℂ) * unitWave ξ a n)) d.P (𝓝 0) := by
  refine cancel_test hd ξ a ?_
  intro j hj D' he
  by_contra hh
  have hv := D'.pretends hh
  rw [he] at hv
  exact hn (hj.untwist (NeZero.pos _) ξ hv)

end Pythagorean.Signal

