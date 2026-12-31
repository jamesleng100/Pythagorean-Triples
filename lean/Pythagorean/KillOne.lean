import Pythagorean.ValuationSeparation
import Pythagorean.ValuationRetraction
import Pythagorean.ValuationCoordinates

/-!
# Removing one infinite-order defect at a time

After a homomorphism changes the scalar values by a locally finite
factor, every valuation is still locally finite. The next correction
therefore preserves this invariant. Previously torsion elements stay
torsion under all further corrections.
-/

noncomputable section

namespace Pythagorean.Local

open Set

variable {K : Type} [Field K] {f : D → Kˣ}

theorem ValuationControl.transport (h : ValuationControl f) (φ : Kˣ →* Kˣ)
    (hv : FiniteNear (fun q => f q / φ (f q))) : ValuationControl (φ ∘ f) := by
  intro V
  have hh := (h V).div (hv.map (sizeMap V))
  simpa only [Function.comp_def,map_div,div_div_cancel] using hh

theorem torsion_map {G H : Type} [CommGroup G] [CommGroup H]
    (u : G →* H) {a : G} (ha : IsOfFinOrder a) : IsOfFinOrder (u a) := by
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow,he,map_one]⟩

theorem FiniteNear.mul {G : Type} [CommGroup G] {a b : D → G}
    (ha : FiniteNear a) (hb : FiniteNear b) : FiniteNear (fun q => a q * b q) := by
  obtain ⟨A,hA,h⟩ := ha
  obtain ⟨B,hB,h'⟩ := hb
  refine ⟨_,hA.image2 (· * ·) hB,?_⟩
  filter_upwards [h,h'] with q hq hr
  exact ⟨_,hq,_,hr,rfl⟩

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [IsAlgClosed K]

include p in
theorem kill_unit (h : ValuationControl f) (x : Kˣ) (hx : ¬ IsOfFinOrder x) :
    ∃ φ : Kˣ →* Kˣ, φ x = 1 ∧ FiniteNear (fun q => f q / φ (f q)) := by
  obtain ⟨V,hV⟩ := nontrivial_value p hx
  have hn : ¬ IsOfFinOrder (sizeMap V x) := by
    intro he
    obtain ⟨n,hn,h₀⟩ := isOfFinOrder_iff_pow_eq_one.mp he
    have h' := congrArg Units.val h₀
    rw [Units.val_pow,Units.val_one] at h'
    exact (one_lt_pow₀ hV hn.ne').ne' h'
  obtain ⟨l,hl⟩ := extend_element x hn
  let k := l.comp (sizeMap V)
  let φ := (MonoidHom.id Kˣ) / k
  have hφ (v : Kˣ) : φ v = v / l (sizeMap V v) := rfl
  refine ⟨φ,by rw [hφ,hl,div_self'],?_⟩
  simpa only [hφ,div_div_cancel,Function.comp_def] using (h V).map l

include p in
theorem ValuationControl.reduce_errors (h : ValuationControl f) (B : Finset Kˣ) :
    ∃ φ : Kˣ →* Kˣ, FiniteNear (fun q => f q / φ (f q)) ∧
      ∀ b ∈ B, IsOfFinOrder (φ b) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨MonoidHom.id Kˣ,?_,by simp⟩
    simp only [MonoidHom.id_apply,div_self']
    exact FiniteNear.of_range finite_range_const
  | @insert x B hx ih =>
    obtain ⟨φ,hφ,ht⟩ := ih
    by_cases he : IsOfFinOrder (φ x)
    · exact ⟨φ,hφ,fun b hb => (Finset.mem_insert.mp hb).elim
        (fun e => e.symm ▸ he) (ht _)⟩
    obtain ⟨ψ,hψ,hv⟩ := kill_unit p (h.transport φ hφ) _ he
    refine ⟨ψ.comp φ,?_,?_⟩
    · simpa only [Function.comp_def,MonoidHom.comp_apply,div_mul_div_cancel] using hφ.mul hv
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simp [hψ]
    exact torsion_map ψ (ht b hb)

end Pythagorean.Local

