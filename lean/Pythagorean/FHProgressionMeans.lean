import Pythagorean.FHPrefix
import Pythagorean.CubePrefixes

/-!
# Arithmetic progression means and the structured part of a multiplicative function
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

/-- The definition of aperiodicity in §2.3 of Frantzikinakis–Host. -/
def Aperiodic (f : ℕ → ℂ) :=
  ∀ q b : ℕ, 0 < q → 0 < b →
    Tendsto (fun N : ℕ => partialSum (fun n => f (q*n+b)) N / (N:ℂ)) atTop (𝓝 0)

/-- One common difference q, all first positive representatives b, and
all initial lengths. The normalization here is the original length N. -/
def SmallAP (q N : ℕ) (δ : ℝ) (f : ℕ → ℂ) :=
  ∀ b ∈ Icc 1 q, ∀ X : ℕ, q*X+b ≤ N →
    ‖partialSum (fun n => f (q*n+b)) X‖ ≤ δ*N

variable {q b X N M : ℕ} {f : ℕ → ℂ} {δ : ℝ}

theorem Aperiodic.small (ha : Aperiodic f) (hq : 0 < q) (hd : 0 < δ) :
    ∀ᶠ N in atTop, SmallAP q N δ f := by
  have ht (b : Icc 1 q) := prefix_small (ha q b hq (mem_Icc.mp b.property).1) hd
  filter_upwards [eventually_all.mpr ht] with N hn
  intro b hb X hx
  exact (hn ⟨b,hb⟩ X ((Nat.le_mul_of_pos_left X hq).trans (by omega))).le

theorem initial_class (hb : b ∈ Icc 1 q) (hx : b ≤ X) :
    (Icc 1 X).filter (fun n => n%q = b%q) =
      insert b ((Icc 1 ((X-b)/q)).image (fun n => q*n+b)) := by
  obtain ⟨hb,hq⟩ := mem_Icc.mp hb
  have hp : 0 < q := hb.trans hq
  ext n
  simp only [mem_filter,mem_insert,mem_image,mem_Icc]
  constructor
  · rintro ⟨⟨hn,hn'⟩,he⟩
    rcases lt_trichotomy n b with hl|rfl|hl
    · have hd := (Nat.modEq_iff_dvd' hl.le).mp (show n ≡ b [MOD q] from he)
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hd
      omega
    · exact Or.inl rfl
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hl.le).mp (show b ≡ n [MOD q] from he.symm)
    have ht' : 0 < t := Nat.pos_of_ne_zero fun h => by rw [h,Nat.mul_zero] at ht; omega
    refine Or.inr ⟨t,⟨ht',?_⟩,by omega⟩
    rw [Nat.le_div_iff_mul_le hp,Nat.mul_comm t q]
    omega
  rintro (rfl|⟨t,⟨_,ht⟩,rfl⟩)
  · exact ⟨⟨hb,hx⟩,rfl⟩
  rw [Nat.le_div_iff_mul_le hp,Nat.mul_comm t q] at ht
  refine ⟨⟨by omega,by omega⟩,?_⟩
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_right q t),Nat.zero_add,Nat.mod_mod]

theorem initial_class_sum (hb : b ∈ Icc 1 q) (hx : b ≤ X) (f : ℕ → ℂ) :
    partialSum (fun n => if n%q = b%q then f n else 0) X =
      f b + partialSum (fun n => f (q*n+b)) ((X-b)/q) := by
  have hp : 0 < q := (mem_Icc.mp hb).1.trans (mem_Icc.mp hb).2
  have hi : Function.Injective (fun n => q*n+b) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel h)
  have hn : b ∉ (Icc 1 ((X-b)/q)).image (fun n => q*n+b) := by
    intro h
    obtain ⟨t,ht,he⟩ := mem_image.mp h
    have := Nat.mul_pos hp (mem_Icc.mp ht).1
    omega
  rw [partialSum,← sum_filter,initial_class hb hx,sum_insert hn,sum_image hi.injOn,partialSum]

theorem SmallAP.residue (h : SmallAP q N δ f) (hf : Multiplicative f)
    (hd : 1 ≤ δ*N) (a : Fin q) (hx : X ≤ N) :
    ‖partialSum (fun n => if n%q = a.val then f n else 0) X‖ ≤ 2*(δ*N) := by
  obtain ⟨b,hb,he⟩ : ∃ b ∈ Icc 1 q, b%q = a.val := by
    have ha := a.isLt
    by_cases hz : a.val = 0
    · exact ⟨q,mem_Icc.mpr ⟨by omega,le_rfl⟩,by simp [hz]⟩
    exact ⟨a.val,mem_Icc.mpr ⟨by omega,ha.le⟩,Nat.mod_eq_of_lt ha⟩
  by_cases hl : b ≤ X
  · rw [← he,initial_class_sum hb hl]
    exact (norm_add_le _ _).trans ((add_le_add ((hf.disk b (mem_Icc.mp hb).1).trans hd)
      (h b hb ((X-b)/q) (by
        have hu := Nat.mul_div_le (X-b) q
        omega))).trans_eq
        (by ring))
  have hh : partialSum (fun n => if n%q = a.val then f n else 0) X = 0 := by
    refine sum_eq_zero fun n hn => if_neg fun hn' => ?_
    have := (mem_Icc.mp hn).1
    have hnb := (mem_Icc.mp hn).2.trans_lt (not_le.mp hl)
    have hq := (mem_Icc.mp hb).2
    have hdiv := (Nat.modEq_iff_dvd' hnb.le).mp
      (show n ≡ b [MOD q] from hn'.trans he.symm)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hnb) hdiv
    omega
  rw [hh,norm_zero]
  linarith

theorem SmallAP.chunk_bound (h : SmallAP q N δ f) (hf : Multiplicative f)
    (hd : 1 ≤ δ*N) {B : ℕ} (r : Cells q B) :
    ‖∑ n ∈ chunk N q B r, f n‖ ≤ 4*δ*N := by
  obtain ⟨X,Y,hx,hy,he⟩ := chunk_sum (N := N) r f
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (h.residue hf hd r.1 hx)
    (h.residue hf hd r.1 hy)).trans_eq (by ring))

theorem SmallAP.smoothing (h : SmallAP q N δ f) (hf : Multiplicative f)
    (hd : 1 ≤ δ*N) (hp : 0 < δ) (hq : 0 < q) {R : ℝ} (hr : 0 ≤ R)
    (hb : 0 < b) (hn : N < M) {K : ZMod M → ℂ} (hk : Kernel q R K) (x : ZMod M) :
    ‖smooth N K f x‖ ≤ Fintype.card (Cells q b) * R * (4*δ) + R/b := by
  let g := fun n => if 0 < n then f n else 0
  have hg (n : ℕ) : ‖g n‖ ≤ 1 := by
    by_cases h : 0 < n
    · simpa only [g,if_pos h] using hf.disk n h
    simp [g,h]
  have he (n) (hn : n ∈ Icc 1 N) : g n = f n := if_pos (mem_Icc.mp hn).1
  have hw : smooth N K g x = smooth N K f x := by
    unfold smooth
    congr 1
    exact sum_congr rfl fun n hn => by rw [he n hn]
  rw [← hw]
  refine hk.smooth_bound hq hr hb hn g hg (α := 4*δ) (fun r => ?_) x
  have hh : (∑ n ∈ chunk N q b r, g n) = ∑ n ∈ chunk N q b r, f n :=
    sum_congr rfl fun n hn => he n (mem_filter.mp hn).1
  rw [hh]
  exact (h.chunk_bound hf hd r).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.le) (by positivity))

end Pythagorean.Cube.FH
