import Pythagorean.KillOne
import Pythagorean.RationalLift

/-!
# Correcting the remaining torsion by lifting from a finite quotient kernel
-/

noncomputable section

namespace Pythagorean.Local

open Set Labels

variable {K : Type} [Field K] {f : D → Kˣ} {B : Finset Kˣ}

theorem torsion_correction (φ : Kˣ →* Kˣ)
    (h : ∀ q r, ∃ d ∈ B, f (q*r) = f q * f r * d)
    (he : ∀ b ∈ B, IsOfFinOrder (φ b)) :
    ∃ η : D →* Kˣ, (range fun q => φ (f q) / η q).Finite := by
  classical
  let n := ∏ b ∈ B, orderOf (φ b)
  have hn : 0 < n := Finset.prod_pos fun b hb => (he b hb).orderOf_pos
  have : NeZero n := ⟨hn.ne'⟩
  let H := rootsOfUnity n K
  let π := QuotientGroup.mk' H
  have hb (b : Kˣ) (h : b ∈ B) : π (φ b) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [show H = rootsOfUnity n K from rfl,mem_rootsOfUnity,← orderOf_dvd_iff_pow_eq_one]
    exact Finset.dvd_prod_of_mem (fun y => orderOf (φ y)) h
  have hm (q r) : π (φ (f (q*r))) = π (φ (f q)) * π (φ (f r)) := by
    obtain ⟨d,hd,hh⟩ := h q r
    rw [hh,map_mul,map_mul,map_mul,map_mul,hb d hd,mul_one]
  let j : D →* (Kˣ ⧸ H) := {
    toFun q := π (φ (f q))
    map_mul' := hm
    map_one' := by
      apply mul_left_cancel (a := π (φ (f 1)))
      rw [← hm,one_mul,mul_one]
  }
  obtain ⟨η,hη⟩ := lift_rationals π (QuotientGroup.mk'_surjective H) j
  have hfin : Finite (H : Set Kˣ) := (inferInstance : Finite (rootsOfUnity n K))
  refine ⟨η,(Set.toFinite (H : Set Kˣ)).subset ?_⟩
  rintro _ ⟨q,rfl⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change π (φ (f q) / η q) = 1
  rw [map_div,hη]
  exact div_self' _

theorem ValuationControl.genuine (h : ValuationControl f)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [IsAlgClosed K]
    (hf : FiniteDefect f) : ∃ η : D →* Kˣ, FiniteNear (fun q => f q / η q) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨φ,hφ,he⟩ := h.reduce_errors p B
  obtain ⟨η,ht⟩ := torsion_correction φ hB he
  refine ⟨η,?_⟩
  simpa only [div_mul_div_cancel] using hφ.mul (.of_range ht)

end Pythagorean.Local

