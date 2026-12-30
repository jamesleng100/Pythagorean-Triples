import Pythagorean.Isotropic

/-!
# The stabilizer of a line for a projective action
-/

noncomputable section

namespace Pythagorean.Recovery

variable {H K V : Type} [CommGroup H] [Field K] [AddCommGroup V] [Module K V]
  {x y z : V}

def SameLine (K : Type) [Field K] [Module K V] (x y : V) : Prop :=
  ∃ a : K, a ≠ 0 ∧ x = a • y

theorem SameLine.symm (h : SameLine K x y) : SameLine K y x := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a⁻¹,inv_ne_zero ha,(inv_smul_smul₀ ha _).symm⟩

theorem SameLine.trans (h : SameLine K x y) (h' : SameLine K y z) : SameLine K x z := by
  obtain ⟨a,ha,hx⟩ := h
  obtain ⟨b,hb,hy⟩ := h'
  exact ⟨a*b,mul_ne_zero ha hb,by rw [hx,hy,mul_smul]⟩

theorem SameLine.map (h : SameLine K x y) (f : V ≃ₗ[K] V) : SameLine K (f x) (f y) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,ha,map_smul f _ _⟩

namespace ProjectiveAction

variable (S : ProjectiveAction H K V)

theorem line_mul (g h : H) (v : V) : SameLine K (S.T g (S.T h v)) (S.T (g*h) v) := by
  obtain ⟨a,ha,he⟩ := S.mul g h
  exact ⟨a,ha,he _⟩

theorem line_one (v : V) : SameLine K (S.T 1 v) v := by
  obtain ⟨w,rfl⟩ := (S.T 1).surjective v
  simpa only [one_mul] using S.line_mul 1 1 w

theorem line_cancel (d : H) (v : V) : SameLine K (S.T d⁻¹ (S.T d v)) v := by
  have h := S.line_mul d⁻¹ d v
  rw [inv_mul_cancel] at h
  exact h.trans (S.line_one v)

def lineStab (z : V) : Subgroup H where
  carrier := {d | SameLine K (S.T d z) z}
  one_mem' := S.line_one _
  mul_mem' := by
    intro g j hg hj
    exact (S.line_mul g j z).symm.trans (((show SameLine K (S.T j z) z from hj).map
      (S.T g)).trans hg)
  inv_mem' := by
    intro g hg
    have he : SameLine K (S.T g z) z := hg
    exact (he.symm.map (S.T g⁻¹)).trans (S.line_cancel _ _)

theorem line_isotropic (hz : z ≠ 0) (g : H) (hg : g ∈ S.lineStab z)
    (j : H) (hj : j ∈ S.lineStab z) : S.β j g = 1 := by
  obtain ⟨a,ha,he⟩ := hg
  obtain ⟨b,hb,hf⟩ := hj
  have hh := S.commute g j z
  rw [hf,map_smul,he,map_smul,hf,smul_smul b a,smul_smul a b,smul_smul] at hh
  have h₀ : b*a = (S.β j g : K) * (a*b) := (smul_left_injective K hz) hh
  apply Units.ext
  change (S.β j g : K) = 1
  apply mul_right_cancel₀ (mul_ne_zero ha hb)
  rw [one_mul,← h₀,mul_comm]

theorem line_infinite [Infinite H] (hz : z ≠ 0) : Infinite (H ⧸ S.lineStab z) :=
  S.infinite_quotient _ (S.line_isotropic hz)

theorem line_coset {g j : H} (h : SameLine K (S.T g z) (S.T j z)) :
    QuotientGroup.mk' (S.lineStab z) g = QuotientGroup.mk' (S.lineStab z) j := by
  have he : j⁻¹*g ∈ S.lineStab z :=
    (S.line_mul j⁻¹ g z).symm.trans ((h.map (S.T j⁻¹)).trans (S.line_cancel _ _))
  have h₀ : QuotientGroup.mk' (S.lineStab z) (j⁻¹*g) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr he
  rw [map_mul,map_inv] at h₀
  exact (inv_mul_eq_one.mp h₀).symm

end ProjectiveAction

end Pythagorean.Recovery
