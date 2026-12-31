import Pythagorean.ActionModule
import Pythagorean.ForbiddenImage
import Pythagorean.CentralDifference

/-!
# Projective correction for a linear action on the generated subgroup
-/

noncomputable section

namespace Pythagorean.Labels.LinearOver

open Projective Projective.Schur Recovery

variable {k H A Λ ι : Type} [Field k] [Group H] [AddCommGroup A] [Module k A] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {m : D → H} {x z t : A}
  {u : ι → Weights} {P : Ultrafilter ι} (h : LinearOver k R)

theorem project {N : Type} [AddCommGroup N] [Module (MonoidAlgebra k H) N]
    [IsSimpleModule (MonoidAlgebra k H) N] {a b d : N}
    (hi : ImageOf (MonoidAlgebra k H) (h.lift x) (h.lift z) (h.lift t) a b d)
    (hs : Active (fun q => R (m q)) u P x z t) :
    ¬ Rare u P {p | groupAction k H N (m (legOne p)) a +
      groupAction k H N (m (legTwo p)) b + d = 0} := by
  intro hr
  apply hs
  apply hr.mono
  intro p hp
  have he : R (m (legOne p)) x + R (m (legTwo p)) z + t = 0 := hp
  have hh := congrArg h.lift he
  rw [map_add,map_add,h.lift_apply,h.lift_apply,map_zero] at hh
  have hj := hi.relations (MonoidAlgebra.of k H (m (legOne p)))
    (MonoidAlgebra.of k H (m (legTwo p))) 1 (by rw [one_smul]; exact hh)
  rw [one_smul] at hj
  exact hj

include h

theorem forbid (hd : DiffuseQuotients u P) (hu : UniformQuotients u P)
    (hc : CentralKernel σ R) (hm : CentralDefect R m) (hg : Generates m)
    (hs : Active (fun q => R (m q)) u P x z t)
    (c : H) (he : σ c = 1) (hb : ¬ Fixes (R c) x z t)
    {n : ℕ} (hn : (n:k) ≠ 0) (hf : Fixes (R (c^n)) x z t) :
    Forbid R m c := by
  have hs' : Active (fun q => R (m q)) u P (R c x - x) (R c z - z) (R c t - t) := by
    apply hs.map (difference R c)
    intro q v
    change (R c * R (m q)) v - R (m q) v = R (m q) (R c v - v)
    rw [map_sub,(hc.commutes _ _ he).symm.eq]
    rfl
  have hn' : h.lift (R c x - x) ≠ 0 ∨ h.lift (R c z - z) ≠ 0 ∨ h.lift (R c t - t) ≠ 0 := by
    by_contra! hh
    have hh' (v) (hv : h.lift (R c v - v) = 0) : R c v = v :=
      sub_eq_zero.mp (h.lift.injective (hv.trans (map_zero _).symm))
    exact hb ⟨hh' _ hh.1,hh' _ hh.2.1,hh' _ hh.2.2⟩
  obtain ⟨N,addN,modN,simpleN,a,b,d,hi⟩ := simple_image (MonoidAlgebra k H) _ _ _ hn'
  have ha : SimpleAction σ R (groupAction k H N) m :=
    ⟨hc,hm,hg,h.respects hi,central k H N⟩
  exact ha.forbid hd hu hi.active (h.project hi hs')
    (h.nontrivial c hn hf.1 hf.2.1 hf.2.2 hi)

theorem patch_generated (hd : DiffuseQuotients u P) (hu : UniformQuotients u P)
    (hc : CentralKernel σ R) (hm : CentralDefect R m) (hg : Generates m)
    (hs : Active (fun q => R (m q)) u P x z t)
    (hf : ∀ c : H, σ c = 1 → ∃ n : ℕ, (n:k) ≠ 0 ∧ Fixes (R (c^n)) x z t) :
    Patch R m x z t := by
  apply Forbid.patch hc
  intro c he hb
  obtain ⟨n,hn,hh⟩ := hf c he
  exact h.forbid hd hu hc hm hg hs c he hb hn hh

end Pythagorean.Labels.LinearOver
