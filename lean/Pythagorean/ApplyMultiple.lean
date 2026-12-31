import Pythagorean.TwoSamples
import Pythagorean.NilDifferences
import Pythagorean.FiniteChange
import Pythagorean.PositivePart

/-!
# Rescaling a positive equation after finite corrections
-/

noncomputable section

namespace Pythagorean.Commuting

open Labels Set

variable {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {u : ι → Weights} {P : Ultrafilter ι} {I : Ideal R} {E : Set Param}
  {x y z t : M} {f g : D → Rˣ}

theorem Common.unit (h : Common I x) (a : Rˣ) : Common I ((a:R) • x) := by
  constructor
  intro r
  rw [h.iff_zero,smul_comm r]
  exact ⟨fun hr => by rw [hr,smul_zero],fun he => by
    have hh := congrArg (fun v : M => (↑(a⁻¹):R) • v) he
    change (↑(a⁻¹):R) • (a:R) • r • x = (↑(a⁻¹):R) • (0:M) at hh
    rw [← mul_smul,Units.inv_mul,one_smul,smul_zero] at hh
    exact hh⟩

theorem Common.scale (h : Common I y) (hx : Common I x) (d : R) :
    Common (ann R (d • x)) (d • y) := by
  constructor
  intro r
  rw [ann_scale hx,h.iff_zero,mul_smul]

def Escaping (g : D → Rˣ) (M : Type) [AddCommGroup M] [Module R M]
    (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ v : M, v ≠ 0 → ∀ w, Rare u P {p | (g (legOne p) : R) • v = w}

theorem escape_change (he : Escaping g M u P) (h : FiniteChange g f) : Escaping f M u P := by
  obtain ⟨B,hB⟩ := h
  intro v hv w
  let A := fun r : Rˣ => {p | (g (legOne p):R) • v = (r:R) • w}
  apply (Rare.finiteUnion (s := B) (E := A) (fun _ _ => he v hv _)).mono
  intro p hp
  obtain ⟨b,hb,hh⟩ := hB (legOne p)
  refine mem_iUnion₂.mpr ⟨b,hb,?_⟩
  change (g (legOne p):R) • v = (b:R) • w
  rw [hh,Units.val_mul,mul_smul,show (f (legOne p):R) • v = w from hp]

theorem Evidence.new_vectors (h : Evidence g I E x z t) (d : R)
    (a b : Rˣ) {A : Set Param}
    (ha : ∀ p ∈ A, p ∈ E ∧ g (legOne p) = f (legOne p)*a ∧ g (legTwo p) = f (legTwo p)*b) :
    Evidence f (ann R (d • x)) A ((a:R) • d • x) ((b:R) • d • z) (d • t) := by
  refine ⟨(h.first.scale h.first d).unit _,(h.second.scale h.first d).unit _,
    h.third.scale h.first d,?_⟩
  intro p hp
  obtain ⟨he,h₁,h₂⟩ := ha p hp
  have hh := congrArg (d • ·) (h.holds p he)
  simp only [smul_add,smul_zero,lhs,rhs,h₁,h₂,Units.val_mul] at hh
  rw [smul_comm d,smul_comm d ((f (legTwo p):R)*b),mul_smul,mul_smul] at hh
  exact hh

theorem Evidence.make_genuine (h : Evidence g I E x z t) (he : ¬ Rare u P E)
    (hg : FiniteDefect g) (hc : FiniteChange g f)
    (d : R) (hd : d • x ≠ 0) (hp : Principal f (ann R (d • x))) :
    ∃ (J : Ideal R) (A : Set Param) (v w y : M), J ≠ ⊤ ∧
      Evidence f J A v w y ∧ (¬ Rare u P A) ∧ Principal f J ∧ Genuine f J := by
  let L := ann R (d • x)
  have hl : L ≠ ⊤ := by
    intro hh
    have hh' : (1:R) ∈ L := hh.symm ▸ Submodule.mem_top
    exact hd ((one_smul R _).symm.trans (show (1:R) • d • x = 0 from hh'))
  obtain ⟨c,hc',hcg⟩ := kill_errors hl (hc.defect hg) hp
  let J := ann R ((c*d) • x)
  have hJ (r : R) : r ∈ J ↔ r*c ∈ L := by
    change r • (c*d) • x = 0 ↔ (r*c) • d • x = 0
    rw [mul_smul,mul_smul]
  have hle : L ≤ J := fun r hr => (hJ _).mpr (L.mul_mem_right _ hr)
  have hnt : J ≠ ⊤ := by
    intro hh
    have h₁ : (1:R) ∈ J := hh.symm ▸ Submodule.mem_top
    exact hc' (by simpa only [one_mul] using (hJ _).mp h₁)
  obtain ⟨B,hB⟩ := hc
  let r := fun q => g q / f q
  have hr : (range r).Finite := B.finite_toSet.subset (by
    rintro _ ⟨q,rfl⟩
    obtain ⟨b,hb,hh⟩ := hB q
    unfold r
    rwa [hh,mul_div_cancel_right])
  obtain ⟨a,b,ha⟩ := fix_pair he hr
  refine ⟨J,_,_,_,_,hnt,h.new_vectors (c*d) a b ?_,ha,fun q => Ideal.radical_mono hle (hp q),
    fun q s => (hJ _).mpr (hcg q s)⟩
  intro p hp'
  exact ⟨hp'.1,(div_eq_iff_eq_mul.mp hp'.2.1).trans (mul_comm _ _),
    (div_eq_iff_eq_mul.mp hp'.2.2).trans (mul_comm _ _)⟩

end Pythagorean.Commuting

