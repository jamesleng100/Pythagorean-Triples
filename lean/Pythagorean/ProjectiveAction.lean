import Pythagorean.ThreeWay
import Pythagorean.ArithRelation

/-!
# Scalar projective actions and recovery on translates
-/

noncomputable section

namespace Pythagorean.Recovery

open Set Module

variable {H K V : Type} [CommGroup H] [Field K] [AddCommGroup V] [Module K V]

structure ProjectiveAction (H K V : Type) [CommGroup H] [Field K] [AddCommGroup V] [Module K V] where
  T : H → V ≃ₗ[K] V
  β : H →* (H →* Kˣ)
  mul : ∀ g j, ∃ c : K, c ≠ 0 ∧ ∀ v, T g (T j v) = c • T (g*j) v
  commute : ∀ g j v, T g (T j v) = (β j g : K) • T j (T g v)
  separates : ∀ x y, x ≠ y → ∃ a, β a x ≠ β a y

namespace ProjectiveAction

variable (S : ProjectiveAction H K V) {η : D →* H} {x z t : V}

def event (η : D →* H) (x z t : V) : Set Param :=
  {p | ∃ a b c : K, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
    a • S.T (η (legOne p)) x + b • S.T (η (legTwo p)) z + c • t = 0}

theorem recover {p : Param} (hp : p ∈ S.event η x z t) (d : H) :
    ThreeWay K (S.T (d * η (legOne p)) x) (S.T (d * η (legTwo p)) z) (S.T d t) := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := hp
  have h := (threeWay_of_relation ha hb hc he).map (S.T d).toLinearMap
  obtain ⟨r,hr,her⟩ := S.mul d (η (legOne p))
  obtain ⟨s,hs,hes⟩ := S.mul d (η (legTwo p))
  change ThreeWay K (S.T d (S.T (η (legOne p)) x))
    (S.T d (S.T (η (legTwo p)) z)) (S.T d t) at h
  rw [her,hes] at h
  have h' := h.scale (inv_ne_zero hr) (inv_ne_zero hs) (one_ne_zero : (1:K) ≠ 0)
  simpa only [inv_smul_smul₀ hr,inv_smul_smul₀ hs,one_smul] using h'

theorem translate_equation {p : Param} (hp : p ∈ S.event η x z t) :
    ∃ a b c : K, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ ∀ d,
      (a * (S.β (η (legOne p)) d : K)) • S.T (η (legOne p)) (S.T d x) +
      (b * (S.β (η (legTwo p)) d : K)) • S.T (η (legTwo p)) (S.T d z) +
      c • S.T d t = 0 := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := hp
  refine ⟨a,b,c,ha,hb,hc,fun d => ?_⟩
  have hh := congrArg (S.T d) he
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_zero,
    S.commute d (η (legOne p)),S.commute d (η (legTwo p)),smul_smul,smul_smul] at hh
  exact hh

end ProjectiveAction

end Pythagorean.Recovery
