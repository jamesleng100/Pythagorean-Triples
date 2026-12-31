import Pythagorean.LinearPatch
import Pythagorean.ChangeModule
import Pythagorean.TamePower
import Pythagorean.FieldCriterion

/-!
# The projective correction in prime and zero characteristic
-/

noncomputable section

namespace Pythagorean.Labels

open Recovery

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}

theorem ProjectivePrime.of_quotients (hd : DiffuseQuotients u P) (hu : UniformQuotients u P) :
    ProjectivePrime u P := by
  intro A H Λ _ _ _ _ _ σ R l hc p hp x z t hs hx hz ht
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (killed p A) :=
    AddCommGroup.zmodModule (fun v : killed p A => Subtype.ext v.2)
  let a : killed p A := ⟨x,hs.first⟩
  let b : killed p A := ⟨z,hs.middle⟩
  let d : killed p A := ⟨t,hs.third⟩
  let φ := autKilled p A
  let ρ := φ.comp R
  have h : LinearOver (ZMod p) ρ := fun g => ZMod.map_smul (ρ g)
  obtain ⟨m,ha,hm⟩ := hc.central_defect
  have hs' : ¬ Rare u P (exactEvent ρ l a b d) :=
    fun hr => hs.active (hr.mono fun _ hh => Subtype.ext hh)
  have hf (c) (he : σ c = 1) :
      ∃ n : ℕ, (n:ZMod p) ≠ 0 ∧ Fixes (ρ (c^n)) a b d := by
    obtain ⟨n,hn,hh⟩ := hc.kernel.tame hp hx hz ht c he
    exact ⟨n,hn,Subtype.ext hh.1,Subtype.ext hh.2.1,Subtype.ext hh.2.2⟩
  obtain ⟨j,hj,h₁,h₂,h₃⟩ := h.patch hd hu (hc.kernel.change φ) ha (hm.change φ) hs' hf
  have he (v : killed p A) (hv : v ∈ commutingPart ρ j) : v.val ∈ commutingPart R j := by
    rintro k hk
    exact congrArg Subtype.val (hv k hk)
  exact ⟨j,hj,he a h₁,he b h₂,he d h₃⟩

theorem ProjectiveRational.of_quotients (hd : DiffuseQuotients u P) (hu : UniformQuotients u P) :
    ProjectiveRational u P := by
  intro A H Λ _ _ _ _ _ σ R l hc x z t hs _
  let ρ := (autQ A).comp R
  have h : LinearOver ℚ ρ := fun g => autQ_linear (R g)
  obtain ⟨m,ha,hm⟩ := hc.central_defect
  have hs' : ¬ Rare u P (exactEvent ρ l (embedQ A x) (embedQ A z) (embedQ A t)) :=
    rational_survives (F := fun q => R (l q)) hs
  have hf (c) (he : σ c = 1) :
      ∃ n : ℕ, (n:ℚ) ≠ 0 ∧ Fixes (ρ (c^n)) (embedQ A x) (embedQ A z) (embedQ A t) := by
    obtain ⟨n,hn,hh⟩ := hc.kernel.exponent
    have he' : ρ (c^n) = 1 := by
      change autQ A (R (c^n)) = 1
      rw [map_pow,hh c he,map_one]
    exact ⟨n,by exact_mod_cast hn.ne',by rw [he']; exact ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨j,hj,_,hz,_⟩ :=
    h.patch hd hu (hc.kernel.change (autQ A)) ha (hm.change (autQ A)) hs' hf
  exact ⟨j,hj,fun q r => hz _ ⟨(q,r),rfl⟩⟩

end Pythagorean.Labels
