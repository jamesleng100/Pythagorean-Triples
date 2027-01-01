import Pythagorean.LoebScale

/-!
# A rank-one Host–Kra inverse problem on prime cycles
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

abbrev Arr (S : Scale) := (i : ℕ) → S.G i → ℂ
abbrev Ph (S : Scale) := (i : ℕ) → S.G i → Circle
abbrev Vec (S : Scale) := (i : ℕ) → S.G i

def val (p : S.Ph) : S.Arr := fun i x => (p i x : ℂ)
def Disk (f : S.Arr) := ∀ i x, ‖f i x‖ ≤ 1

def Silent (f : S.Arr) := Tendsto (fun i => cmean (f i)) S.U (𝓝 0)
def Null (d : ℕ) (f : S.Arr) := Tendsto (fun i => moment d (f i)) S.U (𝓝 0)

/-- Dual description of the factor detected by the U^(d+1) seminorm.
The pairings are bilinear, with arbitrary complex disk-valued tests. -/
def Lower (d : ℕ) (p : S.Ph) :=
  ∀ f : S.Arr, Disk f → Null d f → Silent (f * val p)

def delta (h : S.Vec) (p : S.Ph) : S.Ph := fun i x => p i (x+h i) / p i x

def Character (d : ℕ) (p : S.Ph) := ∀ h : S.Vec, Lower d (delta h p)

/-- The only higher-order inverse hypothesis. If the U^(d+1) norm vanishes
in the limit but U^(d+2) does not, there is a correlating phase whose
translation derivatives belong to the U^(d+1) factor. Order two is left
out, since it can be proved with ordinary finite Fourier analysis. -/
def Inverse : Prop :=
  ∀ S : Scale, ∀ d : ℕ, 0 < d → ∀ f : S.Arr, Disk f →
    Null d f → ¬ Null (d+1) f → ∃ p : S.Ph, Character d p ∧ ¬ Silent (f * val p)

theorem val_mul (p q : S.Ph) : val (p*q) = val p * val q := by
  funext i x
  exact Circle.coe_mul _ _

theorem val_inv (p : S.Ph) (i : ℕ) (x : S.G i) :
    val (p⁻¹) i x = conj (val p i x) := Circle.coe_inv_eq_conj _

theorem val_norm (p : S.Ph) (i : ℕ) (x : S.G i) : ‖val p i x‖ = 1 :=
  Circle.norm_coe _

theorem disk_val (p : S.Ph) : Disk (val p) := fun i x => (val_norm p i x).le

theorem Disk.twist {f : S.Arr} (hf : Disk f) (p : S.Ph) : Disk (f * val p) := by
  intro i x
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul,val_norm,mul_one]
  exact hf _ _

def deriv (h : S.Vec) (f : S.Arr) : S.Arr := fun i => diff (h i) (f i)

theorem Disk.derivative {f : S.Arr} (hf : Disk f) (h : S.Vec) : Disk (deriv h f) := by
  intro i x
  rw [deriv,diff,norm_mul,RCLike.norm_conj]
  exact mul_le_one₀ (hf _ _) (norm_nonneg _) (hf _ _)

theorem val_delta (p : S.Ph) (h : S.Vec) : val (delta h p) = deriv h (val p) := by
  funext i x
  simp only [val,delta,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,deriv,diff]

end Pythagorean.Cube.Scale

