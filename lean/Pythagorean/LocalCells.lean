import Pythagorean.LocalCharacter

/-!
# Local tests at one on the positive rationals

Use logarithmic intervals for the real place, and a subgroup for
a finite set of congruences.
-/

noncomputable section

namespace Pythagorean.Local

open Set Filter

def arch (q : D) : ℝ := Real.log (q.val : ℝ)

theorem real_pos (q : D) : 0 < (q.val : ℝ) := by exact_mod_cast q.property

@[simp] theorem arch_one : arch 1 = 0 := by
  change Real.log ((1:ℚ):ℝ) = 0
  simp

theorem arch_mul (q r : D) : arch (q*r) = arch q + arch r := by
  change Real.log ((q.val*r.val:ℚ):ℝ) = _
  rw [Rat.cast_mul,Real.log_mul (real_pos q).ne' (real_pos r).ne']
  rfl

theorem arch_inv (q : D) : arch q⁻¹ = -arch q := by
  rw [← add_eq_zero_iff_eq_neg,← arch_mul,inv_mul_cancel,arch_one]

theorem arch_div (q r : D) : arch (q/r) = arch q - arch r := by
  rw [div_eq_mul_inv,arch_mul,arch_inv,sub_eq_add_neg]

def modulus (d : ℕ) : Subgroup D where
  carrier := {q | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b.Coprime d ∧ a ≡ b [MOD d] ∧
    posNat a / posNat b = q}
  one_mem' := ⟨1,1,by decide,by decide,Nat.coprime_one_left _,Nat.ModEq.refl _,div_self' _⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,ha,hb,hc,hm,rfl⟩ ⟨x,y,hx,hy,hv,hw,rfl⟩
    refine ⟨a*x,b*y,mul_pos ha hx,mul_pos hb hy,hc.mul_left hv,hm.mul hw,?_⟩
    rw [posNat_mul ha hx,posNat_mul hb hy,div_mul_div_comm]
  inv_mem' := by
    rintro _ ⟨a,b,ha,hb,hc,hm,rfl⟩
    have he : a.Coprime d := by rw [Nat.coprime_iff_gcd_eq_one,hm.gcd_eq]; exact hc
    exact ⟨b,a,hb,ha,he,hm.symm,(inv_div _ _).symm⟩

theorem modulus_mono {d e : ℕ} (h : d ∣ e) : modulus e ≤ modulus d := by
  rintro _ ⟨a,b,ha,hb,hc,hm,rfl⟩
  exact ⟨a,b,ha,hb,hc.of_dvd_right h,hm.of_dvd h,rfl⟩

def cell (d : ℕ) (δ : ℝ) := {q | q ∈ modulus d ∧ |arch q| < δ}

def near : Filter D where
  sets := {s | ∃ d : ℕ, 0 < d ∧ ∃ δ : ℝ, 0 < δ ∧ cell d δ ⊆ s}
  univ_sets := ⟨1,by decide,1,by norm_num,subset_univ _⟩
  sets_of_superset := by
    rintro a b ⟨d,hd,δ,hδ,ha⟩ hab
    exact ⟨d,hd,δ,hδ,ha.trans hab⟩
  inter_sets := by
    rintro a b ⟨d,hd,δ,hδ,ha⟩ ⟨e,he,ε,hε,hb⟩
    refine ⟨d*e,mul_pos hd he,min δ ε,lt_min hδ hε,?_⟩
    rintro q ⟨hq,h⟩
    exact ⟨ha ⟨modulus_mono (dvd_mul_right _ _) hq,(lt_min_iff.mp h).1⟩,
      hb ⟨modulus_mono (dvd_mul_left _ _) hq,(lt_min_iff.mp h).2⟩⟩

theorem eventually_near {P : D → Prop} :
    (∀ᶠ q in near, P q) ↔ ∃ d : ℕ, 0 < d ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ cell d δ, P q :=
  Iff.rfl

variable {q r : D} {δ : ℝ} {d : ℕ}

theorem cell_mem (hd : 0 < d) (hδ : 0 < δ) : cell d δ ∈ near :=
  ⟨d,hd,δ,hδ,Subset.rfl⟩

theorem cell_one (d : ℕ) (hδ : 0 < δ) : (1:D) ∈ cell d δ :=
  ⟨(modulus d).one_mem,by simpa only [arch_one,abs_zero] using hδ⟩

instance : near.NeBot := by
  constructor
  intro he
  obtain ⟨d,_,δ,hδ,h⟩ := (show (∅ : Set D) ∈ near by rw [he]; simp)
  exact h (cell_one d hδ)

theorem cell_inv (h : q ∈ cell d δ) : q⁻¹ ∈ cell d δ :=
  ⟨(modulus d).inv_mem h.1,by rw [arch_inv,abs_neg]; exact h.2⟩

theorem cell_mul (h : q ∈ cell d (δ/2)) (h' : r ∈ cell d (δ/2)) : q*r ∈ cell d δ := by
  refine ⟨(modulus d).mul_mem h.1 h'.1,?_⟩
  rw [arch_mul]
  exact (abs_add_le _ _).trans_lt (by linarith [h.2,h'.2])

end Pythagorean.Local

