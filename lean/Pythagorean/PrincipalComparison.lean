import Pythagorean.PrincipalTolerance

/-!
# Comparing success itself with arbitrary precision

All-heavy success is a union of boundedly many cosets. The discarded
part is controlled for both laws by the uniform light-label bound.
-/

noncomputable section

namespace Pythagorean.Principal

open Set
open scoped Classical

variable {I G : Type} [CommGroup G] {κ ε η : ℝ}

theorem Near.self (μ : Mass G) (hk : 0 ≤ κ) : Near μ μ κ :=
  fun _ _ => by simpa only [sub_self, abs_zero] using hk

theorem Near.weaken {μ ν : Mass G} (h : Near μ ν κ) (he : κ ≤ ε) : Near μ ν ε :=
  fun A ha => (h A ha).trans he

namespace Tree

theorem success_coset (T : Tree I G) (k : ℕ) (u : I → G) :
    Cosetal {x | x ∈ T.pass k ∧ boxAt (T.prefixAt k) x u} := by
  rintro x ⟨hx,hx'⟩ y ⟨_,hy⟩ z ⟨_,hz⟩
  have hh : boxAt (T.prefixAt k) (x / y * z) u := by
    intro i
    change (x i / y i * z i) / u i ∈ T.prefixAt k i
    rw [mul_div_assoc]
    exact (T.prefixAt k i).mul_mem ((hx' i).trans (hy i).symm) (hz i)
  exact ⟨T.stable _ _ _ hx (fun i => (hx' i).trans (hh i).symm), hh⟩

theorem treecompare (I : Type) [Fintype I] (hp : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {G : Type} [CommGroup G] (T : Tree I G)
      (μ ν : Mass (I → G)), Independent ν → Near μ ν κ → ∀ l : ℕ,
        |μ (T.pass l) - ν (T.pass l)| ≤ ε := by
  let d := (Fintype.card I : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let η := min 1 (ε / 4 / (d+1))
  have he : 0 < η := by unfold η; positivity
  have he' : d*η ≤ ε / 4 := by
    have hl := (le_div_iff₀ (by positivity : 0 < d+1)).mp
      (min_le_right (1:ℝ) (ε / 4 / (d+1)))
    change η * (d+1) ≤ ε / 4 at hl
    linarith only [he,hl]
  obtain ⟨κ,hk,h⟩ := light_comparison I he (min_le_left _ _) (by positivity : 0 < ε/4)
  let A := boxesCost I η
  have ha : 0 ≤ A := by unfold A boxesCost; positivity
  let ρ := min κ (ε / 2 / (A+1))
  have hr : 0 < ρ := by unfold ρ; positivity
  have hh : A*ρ ≤ ε/2 := by
    have hl : ρ * (A+1) ≤ ε/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [hr,hl]
  refine ⟨ρ,hr,?_⟩
  intro G _ T μ ν hn hnear l
  let B := {x | allHeavy ν η (T.prefixAt l) x}
  let C := T.pass l
  have hc : Control A (C ∩ B) := control_on_boxes hn.total he _ (T.success_coset l)
  have hb := abs_le.mp (hc.event hr.le hnear)
  have hμ : μ (C \ B) ≤ d*η + ε/4 := h T μ ν hn (hnear.weaken (min_le_left _ _)) l
  have hν : ν (C \ B) ≤ d*η + ε/4 := h T ν ν hn (Near.self _ hk.le) l
  rw [abs_le]
  constructor <;> linarith only [μ.split C B,ν.split C B,μ.nonneg (C \ B),ν.nonneg (C \ B),
    hμ,hν,he',hh,hb]

end Tree

end Pythagorean.Principal

