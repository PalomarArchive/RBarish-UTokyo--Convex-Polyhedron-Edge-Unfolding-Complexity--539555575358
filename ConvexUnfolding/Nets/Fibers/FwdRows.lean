module

public import ConvexUnfolding.Nets.Fibers.CutHolonomy

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Algebraic cores of Lemma 6.11 (row form), Lemma 7.2 (c), Lemma 7.4 rows and R1* Lemma B

Proved (only `propext`, `Classical.choice`, `Quot.sound`; no hypothesis beyond those shown):
* `det_J`: `det(q, J v) = q·v` (used in every row of Lemmas 6.5, 7.4, R1*);
* `lemma611_row_x`, `lemma611_row_y`: **AMB Lemma 6.11 in row form at both endpoints of the cut
  edge**. From FIB2's `Hol.cut_holonomy` (`Φ(q, p) = −q_S(q, p)` for all `q`, `p`), for every
  direction `q`: `det(q, U_{lf y x}(x) − U_{lf x y}(x)) = −Σ_{z∈S} κ_z q·(p_x − p_z)`, and the
  same at `y` once the cut edge itself has equal normal strain in its two faces (`EdgeCompat`,
  TT's `FieldStrain`). This is exactly what P4's Lemma B and AMB Lemma 7.4 (iii), (iv) use: the
  direction `q` is the certificate axis, not the cut edge direction;
* `walk_sum`: a list of nonnegative jumps one of which is `≥ θ` sums to `≥ θ` (R1* §4.6 and
  Lemma 7.4 (iv): the root row is the sum of the crossed jumps);
* `row71`, `row72`, `row72_bound`, `row73_term`: the closed forms (7.1), (7.2) and the term
  bound of (7.3) of AMB Lemma 7.4 (P4 §6), at the root `X_0 = (0, 0)` with sources on `x = 1/2`;
  with `κ > w/2` (`w = ν/T`, the source curvature margin `actual_scanned_curvature_margin`):
  (7.2) `> w/4` and each term of (7.3) `> w/8`; (7.1) `= κ_U y_L d` (its bound is FIB's
  `Place.lemma48_lean`);
* `qnew_row`: AMB Lemma 7.2 case (c): for `r` linear, `q_new = (1 − λ)q + λ q_int`,
  `0 < λ`, `4λ(1 + r(q) + A) ≤ r(q)`, `|r(q_int)| ≤ A`: `r(q_new) > 3 r(q)/4`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.FwdR

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Fib.Hol

theorem det_J (q v : Point Rat) : det q (J v) = dot q v := by
  unfold det J dot; grind

/-! ## Lemma 6.11 in row form -/

section L611
variable (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)

/-- **Lemma 6.11 at `w = x`, row form.** -/
theorem lemma611_row_x (nb : Nat → List Nat) (S : List Nat) (x y : Nat)
    (hcut : ∀ q p : Point Rat, Phi pos u lf q p x y = -qS pos u lf nb S q p) (q : Point Rat) :
    det q (sub (u (lf y x) x) (u (lf x y) x)) = -qS pos u lf nb S q (pos x) := by
  rw [← hcut q (pos x)]
  unfold Phi sigS
  have : dot q (sub (pos x) (pos x)) = 0 := by unfold dot sub; grind
  rw [this]
  unfold det sub; grind

/-- **Lemma 6.11 at `w = y`, row form** (needs equal normal strain on the cut edge itself). -/
theorem lemma611_row_y (nb : Nat → List Nat) (S : List Nat) (x y : Nat)
    (hcut : ∀ q p : Point Rat, Phi pos u lf q p x y = -qS pos u lf nb S q p)
    (hxy : EdgeCompat pos u lf x y) (q : Point Rat) :
    det q (sub (u (lf y x) y) (u (lf x y) y)) = -qS pos u lf nb S q (pos y) := by
  rw [← hcut q (pos y)]
  obtain ⟨hsq, hc⟩ := hxy
  unfold Phi sigS rotOf
  generalize u (lf y x) = A at hc ⊢
  generalize u (lf x y) = B at hc ⊢
  generalize pos x = X at hsq hc ⊢
  generalize pos y = Y at hsq hc ⊢
  have hinv : sq (sub Y X) * (sq (sub Y X))⁻¹ = 1 := Rat.mul_inv_cancel _ hsq
  rw [Rat.div_def, Rat.div_def]
  generalize (sq (sub Y X))⁻¹ = s' at hinv ⊢
  unfold det sq dot sub at *
  grind

end L611

/-! ## R1* Lemma B / Lemma 7.4 (iv): sums of jumps -/

theorem sum_nonneg (l : List Rat) (h : ∀ a ∈ l, 0 ≤ a) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.sum_cons]
    have := h b (by simp)
    have := ih (fun a ha => h a (by simp [ha]))
    grind

/-- Nonnegative jumps, one of them `≥ θ`, sum to `≥ θ`. -/
theorem walk_sum (l : List Rat) (θ : Rat) (h0 : ∀ a ∈ l, 0 ≤ a) (h1 : ∃ a ∈ l, θ ≤ a) : θ ≤ l.sum := by
  induction l with
  | nil => obtain ⟨a, ha, _⟩ := h1; simp at ha
  | cons b l ih =>
    rw [List.sum_cons]
    obtain ⟨a, ha, hθ⟩ := h1
    have hb := h0 b (by simp)
    have hl : 0 ≤ l.sum := sum_nonneg l (fun a ha => h0 a (by simp [ha]))
    rcases List.mem_cons.mp ha with rfl | ha'
    · grind
    · have := ih (fun a ha => h0 a (by simp [ha])) ⟨a, ha', hθ⟩
      grind

/-! ## Lemma 7.4 rows (7.1)–(7.3) at `X_0 = (0,0)` (P4 §6) -/

/-- Points of the source column `x = 1/2`. -/
def colPt (y : Rat) : Point Rat := (1/2, y)

/-- `κ₁ J(w − z₁) + κ₂ J(w − z₂)`: the Lemma 6.11 jump vector for `Sub = {z₁, z₂}`. -/
def jump2 (k1 : Rat) (z1 : Point Rat) (k2 : Rat) (z2 : Point Rat) (w : Point Rat) : Point Rat :=
  add (((k1 * (J (sub w z1)).1), (k1 * (J (sub w z1)).2))) ((k2 * (J (sub w z2)).1), (k2 * (J (sub w z2)).2))

/-- **(7.1)**: `det(R − L, U_g(L) − U_S(L)) = κ_U y_L d` with `R = X_0`, `L = (1/2, y_L)`,
`U = (1/2, y_L + d)`. -/
theorem row71 (kU kL yL d : Rat) :
    det (sub (0, 0) (colPt yL)) (jump2 kU (colPt (yL + d)) kL (colPt yL) (colPt yL)) = kU * yL * d := by
  unfold jump2 colPt J add; unfold det sub; simp only; grind

/-- **(7.2)**, closed form: `det(R − L, U_g(R) − U_S(R)) = κ_U (R−L)·(R−U) + κ_L |R−L|²`. -/
theorem row72 (kU kL yL d : Rat) :
    det (sub (0, 0) (colPt yL)) (jump2 kU (colPt (yL + d)) kL (colPt yL) (0, 0)) =
      kU * dot (sub (0, 0) (colPt yL)) (sub (0, 0) (colPt (yL + d))) + kL * sq (sub (0, 0) (colPt yL)) := by
  unfold jump2 colPt J add; unfold det sq; unfold dot sub; simp only; grind

/-- **(7.2)**, bound: with `κ_U, κ_L > w/2`, `y_L, d > 0`, the row exceeds `w/4` (`= ν/(4T)`). -/
theorem row72_bound (kU kL yL d w : Rat) (hw : 0 < w) (hU : w / 2 < kU) (hL : w / 2 < kL) (hy : 0 < yL)
    (hd : 0 < d) : w / 4 < det (sub (0, 0) (colPt yL)) (jump2 kU (colPt (yL + d)) kL (colPt yL) (0, 0)) := by
  rw [row72]
  unfold sq; unfold dot sub colPt; simp only
  have h1 : 0 < yL * (yL + d) := Rat.mul_pos hy (by grind)
  have h2 : 0 < yL * yL := Rat.mul_pos hy hy
  have hkU : 0 < kU := by grind
  have hkL : 0 < kL := by grind
  have a1 : 0 < kU * (yL * (yL + d)) := Rat.mul_pos hkU h1
  have a2 : 0 < kL * (yL * yL) := Rat.mul_pos hkL h2
  grind

/-- **(7.3)**, one term: `κ_z (A_u − X_0)·(A_z − X_0) = κ_z (1/4 + y_u y_z) > w/8` for
`κ_z > w/2`, `y_u, y_z > 0`. -/
theorem row73_term (kz yu yz w : Rat) (hw : 0 < w) (hk : w / 2 < kz) (hu : 0 < yu) (hz : 0 < yz) :
    w / 8 < kz * dot (sub (colPt yu) (0, 0)) (sub (colPt yz) (0, 0)) := by
  unfold dot sub colPt; simp only
  have hk0 : 0 < kz := by grind
  have a1 : 0 < kz * (yu * yz) := Rat.mul_pos hk0 (Rat.mul_pos hu hz)
  grind

/-! ## Lemma 7.2 case (c): the direction `q_new` -/

/-- **`r(q_new) > 3 r(q)/4`** for a row `r` linear in the direction (`r(q) = det(q, Δ)`). -/
theorem qnew_row (q qi D : Point Rat) (lam A : Rat) (hl0 : 0 < lam)
    (hA : -A ≤ det qi D) (hlam : lam * (4 * (1 + det q D + A)) ≤ det q D) :
    3 * det q D / 4 < det (((1 - lam) * q.1 + lam * qi.1), ((1 - lam) * q.2 + lam * qi.2)) D := by
  have hlin : det (((1 - lam) * q.1 + lam * qi.1), ((1 - lam) * q.2 + lam * qi.2)) D =
      (1 - lam) * det q D + lam * det qi D := by unfold det; simp only; grind
  rw [hlin]
  have h1 : lam * (-A) ≤ lam * det qi D := Rat.mul_le_mul_of_nonneg_left hA (by grind)
  have h2 : 0 < lam * 1 := by grind
  grind

end ConvexUnfolding.SectionI.Fib.FwdR
