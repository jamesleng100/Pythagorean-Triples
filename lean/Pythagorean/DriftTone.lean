import Pythagorean.DriftMode
import Pythagorean.DriftCoordinates
import Pythagorean.Spectrum

/-!
# Removing the power from any sequence of integral-defect coordinates
-/

noncomputable section

namespace Pythagorean.Drift

open CompactCharacters Gaussian Principal Deviations Filter Finset
open scoped Topology Classical

def tone (x : ℝ) := AddCircle.toCircle (wrap x)

theorem tone_add (x y) : tone (x+y) = tone x * tone y := by
  rw [tone,map_add,AddCircle.toCircle_add]
  rfl

theorem tone_sub (x y) : tone (x-y) = tone x / tone y := by
  rw [sub_eq_add_neg,tone_add,div_eq_mul_inv]
  simp only [tone,map_neg,AddCircle.toCircle_neg]

theorem tone_mul {v : D → ℝ} (h : Integral v) (x y : D) :
    tone (v (x*y)) = tone (v x) * tone (v y) := by
  obtain ⟨n,hn⟩ := h x y
  have he := (wrap_zero _).mpr ⟨n,hn.symm⟩
  rw [map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add'] at he
  simp only [tone,he,AddCircle.toCircle_add]

def character {v : D → ℝ} (h : Integral v) : Phase where
  toFun q := tone (v q)
  map_mul' := tone_mul h
  map_one' := by
    apply mul_left_cancel (a := tone (v 1))
    rw [← tone_mul h,one_mul,mul_one]

theorem log_tone (t : ℝ) (q : D) :
    tone (t * Local.arch q) = power (2*Real.pi*t) q := by
  change AddCircle.toCircle (T := (1:ℝ)) ((t * Local.arch q):ℝ) = _
  rw [AddCircle.toCircle_apply_mk,div_one,power_apply,mul_assoc (2*Real.pi)]

variable {ι : Type} {P : Ultrafilter ι} {A : Projection} {L : Eight → Lattice}
  {f g : ι → Lattice → ℝ}

def RealMode (P : Ultrafilter ι) (A : Projection) (L : Eight → Lattice)
    (f : ι → Lattice → ℝ) := Mode P A L (fun k z => tone (f k z))

theorem RealMode.add (hf : RealMode P A L f) (hg : RealMode P A L g) :
    RealMode P A L (fun k z => f k z + g k z) := by
  unfold RealMode at *
  simp only [tone_add]
  exact hf.mul hg

theorem RealMode.sub (hf : RealMode P A L f) (hg : RealMode P A L g) :
    RealMode P A L (fun k z => f k z - g k z) := by
  unfold RealMode at *
  simp only [tone_sub,div_eq_mul_inv]
  simpa only [zpow_neg_one] using hf.mul (hg.zpow (-1))

theorem RealMode.const (P : Ultrafilter ι) (A : Projection) (L : Eight → Lattice)
    (b : ι → ℝ) : RealMode P A L (fun k _ => b k) :=
  Mode.const P A L (fun k => tone (b k))

theorem Mode.slot (P : Ultrafilter ι) (A : Projection) (L : Eight → Lattice)
    (χ : ι → Phase) (ξ : Phase) (ht : ∀ q, Tendsto (fun k => χ k q) P (𝓝 (ξ q)))
    (ha : A.get ξ = 0) (i : Eight) :
    Mode P A L (fun k z => χ k (inputs L z i)) := by
  refine ⟨fun _ => 1,fun k j => if j = i then χ k else 1,
    fun j => if j = i then ξ else 1,?_,?_,?_⟩
  · intro j q
    by_cases hj : j = i
    · simp only [hj,if_true]
      exact ht q
    simp only [if_neg hj]
    exact tendsto_const_nhds
  · intro j
    by_cases hj : j = i <;> simp [hj,ha]
  intro k z
  rw [one_mul,prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  simp

theorem remove_power (P : Ultrafilter ι) (A : Projection) (L : Eight → Lattice)
    (v : ι → D → ℝ) (hv : ∀ k, Integral (v k)) :
    ∃ γ : ℝ, ∀ i, RealMode P A L
      (fun k z => v k (inputs L z i) - γ * Local.arch (inputs L z i)) := by
  let χ := fun k => character (hv k)
  let ω : ι → Spectrum.Ω := fun k => ⟨χ k,fun _ _ => map_mul _ _ _⟩
  obtain ⟨w,_,hw⟩ := isCompact_univ.ultrafilter_le_nhds (P.map ω) (by simp)
  let ξ := Spectrum.phase w
  have ht (q) : Tendsto (fun k => χ k q) P (𝓝 (ξ q)) :=
    ((Spectrum.continuous_phase q).tendsto w).comp (show Tendsto ω P (𝓝 w) from hw)
  let γ := A.get ξ / (2*Real.pi)
  let ψ := power (2*Real.pi*γ)
  have ha : A.get (ξ / ψ) = 0 := by
    unfold ψ
    rw [A.div,A.arch]
    unfold γ
    rw [mul_div_cancel₀ _ (by positivity),sub_self]
  refine ⟨γ,fun i => ?_⟩
  simp only [RealMode,tone_sub,log_tone]
  exact Mode.slot P A L (fun k => χ k / ψ) (ξ / ψ) (fun q => (ht q).div' tendsto_const_nhds) ha i

end Pythagorean.Drift

