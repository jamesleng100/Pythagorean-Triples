import Pythagorean.SignalClasses

/-!
# Dividing the common divisor out of a residue class
-/

noncomputable section

namespace Pythagorean.Signal

open Filter Finset Pythagorean.Cube
open scoped Topology Classical

variable {ι : Type} {p Q a : ℕ} {d : PrimeScale.Data ι Circle} {c : ℂ}

theorem average_rescale {X : ℝ} (hx : 0 < X) (hp : 0 < p) (Q a : ℕ) (χ : D →* Circle) :
    average X (byResidue χ (p*Q) (p*a)) =
      phaseAt χ p / (p:ℂ) * average (X/p) (byResidue χ Q a) := by
  have he : (PrimeScale.interval X).filter (fun n => n%(p*Q) = p*a) =
      ((PrimeScale.interval (X/p)).filter (fun n => n%Q = a)).image (p * ·) := by
    ext n
    simp only [PrimeScale.interval,mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hn,hN⟩,hm⟩
      have hd : p ∣ n := by
        rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_mod_of_dvd n (dvd_mul_right p Q),hm,
          Nat.mul_mod_right]
      obtain ⟨j,rfl⟩ := hd
      have hj : 0 < j := Nat.pos_of_ne_zero fun h => by simp [h] at hn
      rw [Nat.mul_mod_mul_left,Nat.mul_right_inj hp.ne'] at hm
      refine ⟨j,⟨⟨hj,?_⟩,hm⟩,rfl⟩
      rw [Nat.le_floor_iff (by positivity),le_div_iff₀' (by positivity : 0 < (p:ℝ))]
      exact_mod_cast (Nat.le_floor_iff hx.le).mp hN
    rintro ⟨j,⟨⟨hj,hN⟩,hm⟩,rfl⟩
    rw [Nat.le_floor_iff (by positivity),le_div_iff₀' (by positivity : 0 < (p:ℝ))] at hN
    refine ⟨⟨Nat.mul_pos hp hj,?_⟩,by rw [Nat.mul_mod_mul_left,hm]⟩
    rw [Nat.le_floor_iff hx.le]
    exact_mod_cast hN
  have hi : Function.Injective (p * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  simp only [average,byResidue,← sum_filter,he,sum_image hi.injOn]
  have hh : (∑ j ∈ (PrimeScale.interval (X/p)).filter (fun n => n%Q = a), phaseAt χ (p*j)) =
      phaseAt χ p * ∑ j ∈ (PrimeScale.interval (X/p)).filter (fun n => n%Q = a), phaseAt χ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [phaseAt,phaseAt,phaseAt,posNat_mul hp (mem_Icc.mp (mem_filter.mp hj).1).1,
      map_mul,Circle.coe_mul]
  rw [hh,Complex.ofReal_div,Complex.ofReal_natCast]
  have hz : (X:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

theorem class_divide (hd : TendsOne d) (hp : 0 < p) (t : ℝ)
    (h : Tendsto (classSum d Q a (t-Real.log p)) d.P (𝓝 (c/Q))) :
    Tendsto (classSum d (p*Q) (p*a) t) d.P (𝓝 (c/↑(p*Q:ℕ))) := by
  have hs := ((hd p hp).div_const (p:ℂ)).mul h
  rw [show (1:ℂ)/p * (c/Q) = c/↑(p*Q:ℕ) by rw [div_mul_div_comm,one_mul,Nat.cast_mul]] at hs
  refine hs.congr' (Eventually.of_forall fun i => ?_)
  rw [classSum,classSum,average_rescale (d.pos t i) hp,d.shift t hp]

theorem reduce_nonunit (hQ : 0 < Q) (a : Fin Q) (h : ¬ a.val.Coprime Q) :
    ∃ p r b : ℕ, 0 < p ∧ 0 < r ∧ r < Q ∧ b < r ∧ Q = p*r ∧ a.val = p*b := by
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨b,hb⟩ := h₁
  obtain ⟨r,hr⟩ := h₂
  have hr' : 0 < r := Nat.pos_of_ne_zero fun he => by rw [hr,he,mul_zero] at hQ; omega
  have hl : r < Q := by
    rw [hr]
    exact lt_mul_of_one_lt_left hr' hp.one_lt
  have ha := a.isLt
  rw [hb,hr] at ha
  exact ⟨p,r,b,hp.pos,hr',hl,lt_of_mul_lt_mul_left ha (Nat.zero_le _),hr,hb⟩

end Pythagorean.Signal

