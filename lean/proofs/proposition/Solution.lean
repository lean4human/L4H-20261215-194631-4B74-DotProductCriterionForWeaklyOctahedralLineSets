import Target
import Mathlib.Tactic

/-!
Three vectors with nonnegative pairwise dot products lie in a common octant. One of them, say `x`,
satisfies `⟪x, y⟫ * ⟪x, z⟫ ≤ ⟪y, z⟫ * ‖x‖ ^ 2`. Take `x` as the first axis and the part of `y`
orthogonal to `x` as the second axis. The signs of the remaining axes are chosen for `z`. The sign
condition on the triple product allows to orient three representatives in this way.
-/

open scoped RealInnerProductSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The signs of the vectors of an orthonormal basis can be changed. -/
theorem flip_basis (b : OrthonormalBasis (Fin 3) ℝ E3) (e : Fin 3 → ℝ) (he : ∀ i, e i * e i = 1) :
    ∃ b' : OrthonormalBasis (Fin 3) ℝ E3, ∀ i, b' i = e i • b i := by
  have ho : Orthonormal ℝ (Set.domRestrict Set.univ fun i => e i • b i) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, -⟩ ⟨j, -⟩
    change ⟪e i • b i, e j • b j⟫ = _
    simp only [real_inner_smul_left, real_inner_smul_right, b.inner_eq_ite, Subtype.mk.injEq]
    split_ifs with h
    · subst h
      rw [mul_one, he]
    · simp
  obtain ⟨b', hb'⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b', fun i => hb' i (Set.mem_univ i)⟩

/-- Axes that do not see `x` and `y` can be oriented toward `z`. -/
theorem orient_basis (b : OrthonormalBasis (Fin 3) ℝ E3) (x y z : E3)
    (h : ∀ i, (0 ≤ ⟪b i, z⟫ ∧ 0 ≤ ⟪b i, x⟫ ∧ 0 ≤ ⟪b i, y⟫) ∨ (⟪b i, x⟫ = 0 ∧ ⟪b i, y⟫ = 0)) :
    ∃ b' : OrthonormalBasis (Fin 3) ℝ E3,
      ∀ i, 0 ≤ ⟪b' i, x⟫ ∧ 0 ≤ ⟪b' i, y⟫ ∧ 0 ≤ ⟪b' i, z⟫ := by
  obtain ⟨b', hb'⟩ := flip_basis b (fun i => if 0 ≤ ⟪b i, z⟫ then 1 else -1)
    (fun i => by split_ifs <;> norm_num)
  refine ⟨b', fun i => ?_⟩
  rw [hb' i]
  simp only [real_inner_smul_left]
  split_ifs with hz
  · rcases h i with ⟨-, h1, h2⟩ | ⟨h1, h2⟩
    · simpa using ⟨h1, h2, hz⟩
    · simpa [h1, h2] using hz
  · push Not at hz
    rcases h i with ⟨h0, -, -⟩ | ⟨h1, h2⟩
    · linarith
    · simpa [h1, h2] using hz.le

/-- The case in which the first vector is opposite to the largest product. -/
theorem octant_aux {x y z : E3} (hx : x ≠ 0) (hxy : 0 ≤ ⟪x, y⟫) (hxz : 0 ≤ ⟪x, z⟫)
    (h : ⟪x, y⟫ * ⟪x, z⟫ ≤ ⟪y, z⟫ * ⟪x, x⟫) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3, ∀ i, 0 ≤ ⟪b i, x⟫ ∧ 0 ≤ ⟪b i, y⟫ ∧ 0 ≤ ⟪b i, z⟫ := by
  have hN : 0 < ⟪x, x⟫ := real_inner_self_pos.2 hx
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u : E3 := ⟪x, x⟫ • y - ⟪x, y⟫ • x with hu
  have hux : ⟪u, x⟫ = 0 := by
    rw [hu, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm x y]
    ring
  have huy : 0 ≤ ⟪u, y⟫ := by
    rw [hu, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have := real_inner_mul_inner_self_le x y
    linarith
  have huz : 0 ≤ ⟪u, z⟫ := by
    rw [hu, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    linarith
  have hy : ∀ v : E3, ⟪v, x⟫ = 0 → ⟪v, u⟫ = 0 → ⟪v, y⟫ = 0 := by
    intro v h1 h2
    rw [hu, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h1, mul_zero, sub_zero]
      at h2
    exact (mul_eq_zero.1 h2).resolve_left hN.ne'
  by_cases hu0 : u = 0
  · have ho : Orthonormal ℝ (Set.domRestrict {0} (fun _ : Fin 3 => ‖x‖⁻¹ • x)) := by
      constructor
      · intro i
        change ‖‖x‖⁻¹ • x‖ = 1
        simp [norm_smul, hnx.ne']
      · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
        exact absurd (Subtype.ext (hi.trans hj.symm)) hij
    obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
    have h0 : b 0 = ‖x‖⁻¹ • x := hb 0 rfl
    apply orient_basis b x y z
    intro i
    by_cases hi : i = 0
    · subst hi
      left
      rw [h0]
      simp only [real_inner_smul_left]
      exact ⟨by positivity, by positivity, by positivity⟩
    · right
      have h1 : ⟪b i, x⟫ = 0 := by
        have := b.inner_eq_zero hi
        rw [h0, real_inner_smul_right] at this
        exact (mul_eq_zero.1 this).resolve_left (by positivity)
      exact ⟨h1, hy _ h1 (by rw [hu0, inner_zero_right])⟩
  · have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have ho : Orthonormal ℝ (Set.domRestrict {0, 1}
        (fun i : Fin 3 => if i = 0 then ‖x‖⁻¹ • x else ‖u‖⁻¹ • u)) := by
      constructor
      · rintro ⟨i, hi⟩
        change ‖if i = 0 then ‖x‖⁻¹ • x else ‖u‖⁻¹ • u‖ = 1
        split_ifs <;> simp [norm_smul, hnx.ne', hnu.ne']
      · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ hij
        · exact absurd rfl hij
        · change ⟪‖x‖⁻¹ • x, ‖u‖⁻¹ • u⟫ = 0
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm u x, hux]
          simp
        · change ⟪‖u‖⁻¹ • u, ‖x‖⁻¹ • x⟫ = 0
          rw [real_inner_smul_left, real_inner_smul_right, hux]
          simp
        · exact absurd rfl hij
    obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
    have h0 : b 0 = ‖x‖⁻¹ • x := by simpa using hb 0 (by simp)
    have h1 : b 1 = ‖u‖⁻¹ • u := by simpa using hb 1 (by simp)
    apply orient_basis b x y z
    intro i
    by_cases hi : i = 0
    · subst hi
      left
      rw [h0]
      simp only [real_inner_smul_left]
      exact ⟨by positivity, by positivity, by positivity⟩
    · by_cases hi1 : i = 1
      · subst hi1
        left
        rw [h1]
        simp only [real_inner_smul_left]
        exact ⟨by positivity, by rw [hux]; simp, by positivity⟩
      · right
        have h2 : ⟪b i, x⟫ = 0 := by
          have := b.inner_eq_zero hi
          rw [h0, real_inner_smul_right] at this
          exact (mul_eq_zero.1 this).resolve_left (by positivity)
        have h3 : ⟪b i, u⟫ = 0 := by
          have := b.inner_eq_zero hi1
          rw [h1, real_inner_smul_right] at this
          exact (mul_eq_zero.1 this).resolve_left (by positivity)
        exact ⟨h2, hy _ h2 h3⟩

/-- Three vectors with nonnegative dot products lie in a common octant. -/
theorem octant {x y z : E3} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : 0 ≤ ⟪x, y⟫)
    (hxz : 0 ≤ ⟪x, z⟫) (hyz : 0 ≤ ⟪y, z⟫) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3, ∀ i, 0 ≤ ⟪b i, x⟫ ∧ 0 ≤ ⟪b i, y⟫ ∧ 0 ≤ ⟪b i, z⟫ := by
  by_cases h1 : ⟪x, y⟫ * ⟪x, z⟫ ≤ ⟪y, z⟫ * ⟪x, x⟫
  · exact octant_aux hx hxy hxz h1
  by_cases h2 : ⟪y, x⟫ * ⟪y, z⟫ ≤ ⟪x, z⟫ * ⟪y, y⟫
  · obtain ⟨b, hb⟩ := octant_aux hy (by rwa [real_inner_comm]) hyz h2
    exact ⟨b, fun i => ⟨(hb i).2.1, (hb i).1, (hb i).2.2⟩⟩
  exfalso
  push Not at h1 h2
  rw [real_inner_comm x y] at h2
  have h3 := real_inner_mul_inner_self_le x y
  have hN : 0 < ⟪x, x⟫ := real_inner_self_pos.2 hx
  have hM : 0 < ⟪y, y⟫ := real_inner_self_pos.2 hy
  have h4 := mul_lt_mul'' h1 h2 (mul_nonneg hyz hN.le) (mul_nonneg hxz hM.le)
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hyz hxz)
  nlinarith

/-- Orientation of three vectors whose triple product is nonnegative. -/
theorem signs (a b c : ℝ) (h : 0 ≤ c * b * a) :
    ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ 0 ≤ s * c ∧ 0 ≤ t * b ∧ 0 ≤ s * t * a := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · exact ⟨-1, -1, by simp, by simp, by linarith, by linarith,
        by nlinarith [nonneg_of_mul_nonneg_right h (mul_pos_of_neg_of_neg hc hb)]⟩
    · rcases le_total 0 a with ha | ha
      · exact ⟨-1, -1, by simp, by simp, by linarith, by simp [hb], by linarith⟩
      · exact ⟨-1, 1, by simp, by simp, by linarith, by simp [hb], by linarith⟩
    · have : a ≤ 0 := by
        by_contra ha
        push Not at ha
        nlinarith [mul_pos (mul_pos (neg_pos.2 hc) hb) ha]
      exact ⟨-1, 1, by simp, by simp, by linarith, by linarith, by linarith⟩
  · rcases le_total 0 b with hb | hb <;> rcases le_total 0 a with ha | ha
    · exact ⟨1, 1, by simp, by simp, by simp [hc], by linarith, by linarith⟩
    · exact ⟨-1, 1, by simp, by simp, by simp [hc], by linarith, by linarith⟩
    · exact ⟨-1, -1, by simp, by simp, by simp [hc], by linarith, by linarith⟩
    · exact ⟨1, -1, by simp, by simp, by simp [hc], by linarith, by linarith⟩
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · have : a ≤ 0 := by
        by_contra ha
        push Not at ha
        nlinarith [mul_pos (mul_pos hc (neg_pos.2 hb)) ha]
      exact ⟨1, -1, by simp, by simp, by linarith, by linarith, by linarith⟩
    · rcases le_total 0 a with ha | ha
      · exact ⟨1, 1, by simp, by simp, by linarith, by simp [hb], by linarith⟩
      · exact ⟨1, -1, by simp, by simp, by linarith, by simp [hb], by linarith⟩
    · exact ⟨1, 1, by simp, by simp, by linarith, by linarith,
        by nlinarith [nonneg_of_mul_nonneg_right h (mul_pos hc hb)]⟩

theorem one_sign {b : OrthonormalBasis (Fin 3) ℝ E3} {v : E3} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : ∀ i, 0 ≤ ⟪b i, s • v⟫) : (∀ i, 0 ≤ ⟪b i, v⟫) ∨ (∀ i, ⟪b i, v⟫ ≤ 0) := by
  rcases hs with rfl | rfl
  · left
    intro i
    simpa using h i
  · right
    intro i
    simpa using h i

/-- The product test gives a common octant for three lines. -/
theorem triple_octant {p q r : Projectivization ℝ E3}
    (h : 0 ≤ ⟪p.rep, q.rep⟫ * ⟪p.rep, r.rep⟫ * ⟪q.rep, r.rep⟫) :
    sameOctant56328 {p, q, r} := by
  obtain ⟨s, t, hs, ht, h1, h2, h3⟩ := signs _ _ _ h
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨b, hb⟩ := octant (x := p.rep) (y := s • q.rep) (z := t • r.rep) p.rep_nonzero
    (smul_ne_zero hs0 q.rep_nonzero)
    (by rwa [real_inner_smul_right]) (by rwa [real_inner_smul_right])
    (by rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]; exact h3)
  refine ⟨b, ?_⟩
  rintro l (rfl | rfl | rfl)
  · exact Or.inl fun i => (hb i).1
  · exact one_sign hs fun i => (hb i).2.1
  · exact one_sign ht fun i => (hb i).2.2

/-- The dot product of two vectors from a pair of opposite octants. -/
theorem inner_sign (b : OrthonormalBasis (Fin 3) ℝ E3) {v : E3}
    (h : (∀ i, 0 ≤ ⟪b i, v⟫) ∨ (∀ i, ⟪b i, v⟫ ≤ 0)) :
    ∃ s : ℝ, s * s = 1 ∧ ∀ i, 0 ≤ s * ⟪b i, v⟫ := by
  rcases h with h | h
  · exact ⟨1, by norm_num, fun i => by simpa using h i⟩
  · exact ⟨-1, by norm_num, fun i => by simpa using h i⟩

theorem inner_nonneg_of_signs (b : OrthonormalBasis (Fin 3) ℝ E3) {v w : E3} {s t : ℝ}
    (hv : ∀ i, 0 ≤ s * ⟪b i, v⟫) (hw : ∀ i, 0 ≤ t * ⟪b i, w⟫) : 0 ≤ s * t * ⟪v, w⟫ := by
  rw [← b.sum_inner_mul_inner v w, Finset.mul_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have := mul_nonneg (hv i) (hw i)
  rw [real_inner_comm (b i) v]
  linarith

theorem product_of_octant {p q r : Projectivization ℝ E3} (h : sameOctant56328 {p, q, r}) :
    0 ≤ ⟪p.rep, q.rep⟫ * ⟪p.rep, r.rep⟫ * ⟪q.rep, r.rep⟫ := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨s, hs, h1⟩ := inner_sign b (hb p (by simp))
  obtain ⟨t, ht, h2⟩ := inner_sign b (hb q (by simp))
  obtain ⟨u, hu, h3⟩ := inner_sign b (hb r (by simp))
  have := mul_nonneg (mul_nonneg (inner_nonneg_of_signs b h1 h2) (inner_nonneg_of_signs b h1 h3))
    (inner_nonneg_of_signs b h2 h3)
  have e : s * t * ⟪p.rep, q.rep⟫ * (s * u * ⟪p.rep, r.rep⟫) * (t * u * ⟪q.rep, r.rep⟫) =
      (s * s) * (t * t) * (u * u) * (⟪p.rep, q.rep⟫ * ⟪p.rep, r.rep⟫ * ⟪q.rep, r.rep⟫) := by ring
  rw [e, hs, ht, hu] at this
  linarith

theorem criterion (S : Set (Projectivization ℝ E3)) :
    weakOctant56328 S ↔ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
      0 ≤ ⟪p.rep, q.rep⟫ * ⟪p.rep, r.rep⟫ * ⟪q.rep, r.rep⟫ := by
  constructor
  · intro h p hp q hq r hr
    by_cases hpq : p = q
    · subst hpq
      rw [mul_assoc]
      exact mul_nonneg real_inner_self_nonneg (mul_self_nonneg _)
    by_cases hpr : p = r
    · subst hpr
      rw [real_inner_comm p.rep q.rep]
      nlinarith [mul_nonneg (real_inner_self_nonneg (x := p.rep)) (mul_self_nonneg ⟪p.rep, q.rep⟫)]
    by_cases hqr : q = r
    · subst hqr
      exact mul_nonneg (mul_self_nonneg _) real_inner_self_nonneg
    refine product_of_octant (h _ ?_ (Set.ncard_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩))
    rintro l (rfl | rfl | rfl) <;> assumption
  · intro h T hT hc
    obtain ⟨p, q, r, -, -, -, rfl⟩ := Set.ncard_eq_three.1 hc
    exact triple_octant (h p (hT (by simp)) q (hT (by simp)) r (hT (by simp)))

theorem wishpool_solution : wishpool_target_prop := criterion
