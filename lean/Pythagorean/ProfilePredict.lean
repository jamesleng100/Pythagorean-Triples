import Pythagorean.SignalCentered

/-!
# Finite restrictions that can have a nonzero mean on a progression
-/

noncomputable section

namespace Pythagorean.Profiles

open Filter Finset Sieve Concentration Spectrum Signal
open scoped Topology Classical

variable {ι F : Type} [CommGroup F] {Q : ℕ} {A : D →* F} {ξ : F →* Circle}

def Matches (A : D →* F) (ξ : F →* Circle) (Q : ℕ) (B : Set ℕ) :=
  ∃ (j : D →* (ZMod Q)ˣ) (χ : (ZMod Q)ˣ →* Circle), UnitLift j ∧
    ∀ p : ℕ, p.Prime → p ∉ B → ξ (A (posNat p)) = χ (j (posNat p))

def Predictable (A : D →* F) (ξ : F →* Circle) :=
  ∃ (Q : ℕ) (B : Set ℕ), 0 < Q ∧ Sparse B ∧ Matches A ξ Q B

theorem sparse_equal {G : Type} [CommGroup G] [Finite G] (d : Signal.Data ι)
    (h : d.value 0 ≠ 0) (u : D →* G) (η : G →* Circle) (he : d.χ = η.comp u) :
    ∃ B : Set ℕ, Sparse B ∧ ∀ p : ℕ, p.Prime → p ∉ B → d.χ (posNat p) = 1 := by
  have hpow (p : ℕ) (_ : p.Prime) (_ : p ∉ d.bad) :
      (d.χ (posNat p))^(Nat.card G) = 1 := by
    rw [he,MonoidHom.comp_apply,← map_pow,pow_card_eq_one',map_one]
  have ht := d.constant_of_power Nat.card_pos hpow
  have hf : (Set.range d.χ).Finite := by
    rw [he]
    exact (Set.finite_range η).subset (fun _ ⟨q,hq⟩ => ⟨u q,hq⟩)
  obtain ⟨ε,hε,hg⟩ := finite_gap hf
  have hh := mul_pos hε (norm_pos_iff.mpr h)
  refine ⟨_,d.sparse_deviation 0 hh,fun p _ hp => ?_⟩
  have hb := d.good 0 hp
  rw [Signal.Data.deviation,ht (0-Real.log p),← sub_one_mul,norm_mul] at hb
  exact hg _ (lt_of_mul_lt_mul_right hb (norm_nonneg _))

variable [Finite F]

theorem twist_predicts [NeZero Q] {j : D →* (ZMod Q)ˣ} (hj : UnitLift j)
    (χ : (ZMod Q)ˣ →* Circle) (d : Signal.Data ι)
    (he : d.χ = ξ.comp A * χ.comp j) (h : d.value 0 ≠ 0) : Predictable A ξ := by
  let η : F × (ZMod Q)ˣ →* Circle := (ξ.comp (.fst _ _)) * (χ.comp (.snd _ _))
  have hu : d.χ = η.comp (A.prod j) := by
    rw [he]
    exact MonoidHom.ext fun _ => rfl
  obtain ⟨B,hB,hp⟩ := sparse_equal d h _ _ hu
  refine ⟨Q,B,NeZero.pos _,hB,j,χ⁻¹,hj,?_⟩
  intro p hpr hb
  have hx := hp p hpr hb
  rw [he,MonoidHom.mul_apply,MonoidHom.comp_apply,MonoidHom.comp_apply] at hx
  rw [MonoidHom.inv_apply]
  exact eq_inv_of_mul_eq_one_left hx

theorem cancel_flat {d : PrimeScale.Data ι Circle}
    (hd : Coherent d (ξ.comp A)) (hn : ¬ Predictable A ξ) : Flat d 0 := by
  refine ⟨by simp,Or.inl rfl,?_⟩
  intro Q a t
  rw [zero_div]
  letI : NeZero Q := ⟨(Nat.zero_lt_of_lt a.isLt).ne'⟩
  have : Finite ((ZMod Q)ˣ →* Circle) := finite_dual _
  let _ := Fintype.ofFinite ((ZMod Q)ˣ →* Circle)
  have hx : Coherent (dilate d t) (ξ.comp A) := hd
  have hh (χ : (ZMod Q)ˣ →* Circle) : Tendsto (twistSum d χ a t) d.P (𝓝 0) := by
    refine cancel_test hx χ a ?_
    intro j hj D' he
    exact Classical.byContradiction (fun h => hn (twist_predicts hj χ D' he h))
  have hu := tendsto_finsetSum univ fun χ _ => hh χ
  rw [sum_const_zero] at hu
  exact hu.congr' (Eventually.of_forall fun i => (classSum_expansion a t i).symm)

end Pythagorean.Profiles

