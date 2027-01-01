import Pythagorean.FHConvolution
import Pythagorean.FHCharacter

/-!
# Averaging translates and normalizing the uniform component
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Scale
variable {S : Scale} {K u : S.Arr} {p : S.Ph}

def Probability (K : S.Arr) := ∀ i, avg (fun x => ‖K i x‖) = 1

def filtered (K u : S.Arr) : S.Arr := fun i => conv (K i) (u i)

def half (u : S.Arr) : S.Arr := fun i x => (2:ℂ)⁻¹ * u i x

theorem filtered_disk (hk : Probability K) (hu : Disk u) : Disk (filtered K u) :=
  fun i => conv_disk (hk i) (hu i)

theorem filtered_silent (hk : Probability K)
    (hu : ∀ a : S.Vec, Silent (u * Scale.val (translatePh a p))) :
    Silent (filtered K u * Scale.val p) := by
  let F (i : ℕ) (t : S.G i) := cmean (fun x => u i x * Scale.val p i (x+t))
  have he (i : ℕ) : ∃ t, ∀ y, ‖F i y‖ ≤ ‖F i t‖ := by
    obtain ⟨t,_,ht⟩ := exists_max_image univ (fun t => ‖F i t‖) univ_nonempty
    exact ⟨t,fun y => ht _ (mem_univ _)⟩
  choose a ha using he
  have hlim : Tendsto (fun i => F i (a i)) S.U (𝓝 0) := hu a
  refine squeeze_zero_norm (fun i => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hlim)
  change ‖cmean (conv (K i) (u i) * Scale.val p i)‖ ≤ _
  rw [conv_pair]
  exact weighted_bound (hk i) (ha i)

theorem half_disk (hk : Probability K) (hu : Disk u) :
    Disk (half (u - filtered K u)) := by
  intro i x
  rw [half,norm_mul,norm_inv,show ‖(2:ℂ)‖ = 2 by norm_num,Pi.sub_apply,Pi.sub_apply]
  have h := (norm_sub_le (u i x) (filtered K u i x)).trans
    (add_le_add (hu i x) (filtered_disk hk hu i x))
  linarith

theorem half_silent {v : S.Arr} (hu : Silent (u * Scale.val p)) (hv : Silent (v * Scale.val p)) :
    Silent (half (u-v) * Scale.val p) := by
  have he (i : ℕ) : cmean ((half (u-v) * Scale.val p) i) =
      (2:ℂ)⁻¹ * (cmean ((u * Scale.val p) i) - cmean ((v * Scale.val p) i)) := by
    rw [← Sieve.mean_sub,← Sieve.mean_mul]
    apply congrArg cmean
    funext x
    simp only [half,Pi.mul_apply,Pi.sub_apply]
    ring
  simp only [Silent,he]
  unfold Silent at hu hv
  simpa only [sub_zero,mul_zero] using (hu.sub hv).const_mul (2:ℂ)⁻¹

end Pythagorean.Cube.FH

