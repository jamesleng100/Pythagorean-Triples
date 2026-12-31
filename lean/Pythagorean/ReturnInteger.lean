import Pythagorean.BohrReturn

/-!
# A bounded error in an integer coordinate has integral return limits
-/

noncomputable section

namespace Pythagorean.Bohr

open CompactCharacters Labels Set Filter
open scoped Topology

variable {I : Type} {P : Ultrafilter I} {a : I → D}

theorem AtOne.real (ha : AtOne P a) (U : D → ℝ) (hU : ∀ q r, U (q*r) = U q + U r) :
    Tendsto (fun i => wrap (U (a i))) P (𝓝 0) := by
  let f : D →* Torus := {
    toFun q := Multiplicative.ofAdd (wrap (U q))
    map_one' := by
      have hh := hU 1 1
      rw [one_mul] at hh
      rw [show U 1 = 0 by linarith,map_zero]
      rfl
    map_mul' q r := by rw [hU,map_add]; rfl
  }
  exact ha f

theorem int_character (χ : Multiplicative ℤ →* Torus) :
    ∃ t : ℝ, ∀ k, (χ k).toAdd = wrap (t * Labels.toReal k) := by
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ))
    (χ (Multiplicative.ofAdd (1:ℤ))).toAdd
  change wrap t = _ at ht
  refine ⟨t,fun k => ?_⟩
  have hk : (Multiplicative.ofAdd (1:ℤ)) ^ k.toAdd = k := by
    apply Multiplicative.toAdd.injective
    simp
  have he := congrArg χ hk
  rw [map_zpow] at he
  calc
    _ = k.toAdd • (χ (Multiplicative.ofAdd (1:ℤ))).toAdd := by
      conv_lhs => rw [← he]
      simp
    _ = _ := by rw [← ht,← map_zsmul,zsmul_eq_mul,mul_comm]; rfl

theorem returns_integer {f : D → Multiplicative ℤ} (hf : FiniteDefect f) : Returns f := by
  obtain ⟨C,hC,hf'⟩ := hf.real_bound
  obtain ⟨U,hU,hh⟩ := homogenize (f := fun q => Labels.toReal (f q)) hC hf'
  let d (q : D) := Labels.toReal (f q) - U q
  have hd (q) : d q ∈ Icc (-C) C := abs_le.mp (by unfold d; rw [abs_sub_comm]; exact hh q)
  obtain ⟨N,hN⟩ := exists_nat_gt C
  refine ⟨Multiplicative.ofAdd '' Icc (-(N:ℤ)) N,(finite_Icc _ _).image _,?_⟩
  intro J F q hq
  obtain ⟨b,hb,hl⟩ := isCompact_Icc.ultrafilter_le_nhds (F.map fun j => d (q j))
    (le_principal_iff.mpr (show ∀ᶠ j in (F : Filter J), d (q j) ∈ Icc (-C) C from
      Eventually.of_forall fun _ => hd _))
  have ht : Tendsto (fun j => d (q j)) F (𝓝 b) := hl
  have hw (r : D) : wrap (d r) = -wrap (U r) := by
    unfold d
    rw [map_sub,(wrap_zero (Labels.toReal (f r))).mpr ⟨(f r).toAdd,rfl⟩,zero_sub]
  have hb' : wrap b = 0 := by
    have he := (continuous_wrap.tendsto b).comp ht
    have hz := (hq.real U hU).neg
    rw [neg_zero] at hz
    exact tendsto_nhds_unique he (hz.congr' (Eventually.of_forall fun j => (hw _).symm))
  obtain ⟨n,hn⟩ := (wrap_zero b).mp hb'
  have hbnd : |(n:ℝ)| ≤ (N:ℝ) := by rw [hn]; exact (abs_le.mpr hb).trans hN.le
  have hn' : |n| ≤ (N:ℤ) := by exact_mod_cast hbnd
  refine ⟨Multiplicative.ofAdd n,⟨n,abs_le.mp hn',rfl⟩,fun χ => ?_⟩
  obtain ⟨t,hχ⟩ := int_character χ
  have he := ((continuous_wrap.tendsto _).comp (ht.const_mul t)).add
    (hq.real (fun r => t * U r) (by intro r s; rw [hU,mul_add]))
  rw [add_zero] at he
  change Tendsto (fun j => (χ (f (q j))).toAdd) F (𝓝 (χ (Multiplicative.ofAdd n)).toAdd)
  simp only [hχ]
  rw [show Labels.toReal (Multiplicative.ofAdd n) = b from hn]
  refine he.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  unfold d
  rw [← map_add,← mul_add,sub_add_cancel]

end Pythagorean.Bohr

