module

public import ConvexUnfolding.Nets.Fibers.H2FromRoots
public import ConvexUnfolding.Nets.Fibers.FiberInstance
public import ConvexUnfolding.Nets.Fibers.SourceLoads
public import ConvexUnfolding.Nets.TheoremT.ConInst

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The fiber hypotheses for the constructed body from per-root data

Proved:
* `gamma_mu`: `2·GammaFHT γ N T < (ν/T)/64` for `γ ≥ 608`, `N, T ≥ 1`. With `μ = ν/(64T)` (the score
  bound of Lemma 4.4, `Loads.lemma44_root_lean`) and the threshold `Γ = GammaFHT (gammaExponent p)
  N T` of `corT_con_body`, this is the hypothesis `2Γ < μ` of `RM.root_reject_mask` (`gammaExponent ≥ 2337`
  by `HSchedule.gamma_lines`);
* `fib_geoCon_roots`: the four fiber conclusions (`UaSpec`, `H2aSpec`, `H2bSpec`, `UbSpec`) for
  the constructed mesh `meshOf (Con.bodyData H x)` at every height `H`, from `TheoremVSpec`, `DecodedSpec`,
  per-root `RootData` (H2'(a1)), per-bad-block `CutData` (H2'(b)), `UaForwardSpec`, `UbForwardSpec`.
  `H2aSpec`/`H2bSpec` are not hypotheses; `CheckSpec` is `check_spec_con`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.FR

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib.HR
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.CountingSimplePadding Complexity

theorem gamma_mu (g N T : Nat) (hg : 608 ≤ g) (hN : 0 < N) (hT : 0 < T) :
    2 * GammaFHT g N T < (SourcePlacementInputs.nu / (T:Rat)) / 64 := by
  have hNp : (1:Rat) ≤ N := by have := Rat.natCast_le_natCast.mpr hN; simpa using this
  have hTp : (1:Rat) ≤ T := by have := Rat.natCast_le_natCast.mpr hT; simpa using this
  have hT0 : (0:Rat) < T := by grind
  have hA := power_pos 600
  have hx0 : 0 < power 608 * (T:Rat) := Rat.mul_pos (power_pos 608) hT0
  have hxy : power 608 * (T:Rat) ≤ power g * ((N:Rat) * ((T:Rat) * (T:Rat))) := by
    have h1 := power_mono 608 g hg
    have h2 : (T:Rat) ≤ (N:Rat) * ((T:Rat) * (T:Rat)) := by
      have a := Rat.mul_le_mul_of_nonneg_left hTp (Rat.le_of_lt hT0)
      have b := Rat.mul_le_mul_of_nonneg_right hNp (Rat.mul_nonneg (Rat.le_of_lt hT0) (Rat.le_of_lt hT0))
      grind
    exact mul_le_mul4 _ _ _ _ (Rat.le_of_lt (power_pos 608)) (Rat.le_of_lt hT0) h1 h2
  have hG : GammaFHT g N T ≤ 1 / (power 608 * (T:Rat)) := one_div_anti _ _ hx0 hxy
  have h608 : power 608 = power 600 * 256 := by
    rw [show 608 = 600 + 8 from rfl, power_add]; rfl
  have hnu : SourcePlacementInputs.nu = 1 / power 600 := rfl
  -- a = 1/(256 z), b = (1/A)/T/64, z = A·T
  have hz : 0 < power 600 * (T:Rat) := Rat.mul_pos hA hT0
  have ea : (1 / (power 608 * (T:Rat))) * (power 600 * (T:Rat)) = 1/256 := by
    rw [h608]; simp only [Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
    have : (power 600)⁻¹ * power 600 = 1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt hA)
    have : (T:Rat)⁻¹ * (T:Rat) = 1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt hT0)
    grind
  have eb : ((1 / power 600) / (T:Rat) / 64) * (power 600 * (T:Rat)) = 1/64 := by
    simp only [Rat.div_def, Rat.one_mul]
    have : (power 600)⁻¹ * power 600 = 1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt hA)
    have : (T:Rat)⁻¹ * (T:Rat) = 1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt hT0)
    grind
  have hb4 : (1 / power 600) / (T:Rat) / 64 = 4 * (1 / (power 608 * (T:Rat))) := by
    have h0 : ((1 / power 600) / (T:Rat) / 64 - 4 * (1 / (power 608 * (T:Rat)))) * (power 600 * (T:Rat)) = 0 := by
      grind
    rcases Rat.mul_eq_zero.mp h0 with h | h
    · grind
    · exact absurd h (Rat.ne_of_gt hz)
  have hapos : 0 < 1 / (power 608 * (T:Rat)) := by
    simp only [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr hx0
  rw [hnu, hb4]
  grind

/-- **The four fiber conclusions for the constructed mesh, `H2aSpec`/`H2bSpec` from per-root data.** -/
theorem fib_geoCon_roots (H : W → Nat) (extW : W → W)
    (hV : TheoremVSpec (Con.bodyData H))
    (hDec : DecodedSpec (fun x => meshOf (Con.bodyData H x)))
    (hD0 : ∀ x src, BinarySource.parse x = some src → ∀ m : W,
      m.length = (meshOf (Con.bodyData H x)).edges.length →
      MaskAdapter.check (meshOf (Con.bodyData H x)) m = true → ∀ o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      (BinarySource.compileSource src).target + 1 ≤
        SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==0)) →
      RootData (srcN x) m 0 (meshOf (Con.bodyData H x)))
    (hD1 : ∀ x src, BinarySource.parse x = some src → ∀ m : W,
      m.length = (meshOf (Con.bodyData H x)).edges.length →
      MaskAdapter.check (meshOf (Con.bodyData H x)) m = true → ∀ o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      2*(BinarySource.compileSource src).target + 1 ≤
        SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==1)) →
      RootData (srcN x) m 1 (meshOf (Con.bodyData H x)))
    (hD2 : ∀ x src, BinarySource.parse x = some src → ∀ m : W,
      m.length = (meshOf (Con.bodyData H x)).edges.length →
      MaskAdapter.check (meshOf (Con.bodyData H x)) m = true → ∀ o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      ∀ i, i < 3*(BinarySource.compileSource src).triples → o.getD i 0 = 2 →
      RootData (srcN x) m 2 (meshOf (Con.bodyData H x)))
    (hDb : ∀ x src, BinarySource.parse x = some src → ∀ m : W,
      m.length = (meshOf (Con.bodyData H x)).edges.length →
      MaskAdapter.check (meshOf (Con.bodyData H x)) m = true →
      ∀ ss : List Bool, ss.length = (BinarySource.compileSource src).triples →
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m)
        (CountingPadding.owners (liftBits ss)) →
      ∀ t, t < (BinarySource.compileSource src).triples →
      ((srcOf src (layoutOf x) m).drop (9*t)).take 9 = badBlock (ss.getD t false) →
      CutData (meshOf (Con.bodyData H x)) m)
    (hUaF : UaForwardSpec (fun x => meshOf (Con.bodyData H x)) extW)
    (hUbF : UbForwardSpec (fun x => meshOf (Con.bodyData H x)) extW) :
    UaSpec (fun x => meshOf (Con.bodyData H x)) extW ∧
    H2aSpec (fun x => meshOf (Con.bodyData H x)) ∧
    H2bSpec (fun x => meshOf (Con.bodyData H x)) ∧
    UbSpec (fun x => meshOf (Con.bodyData H x)) extW (CanB.geoCon H) :=
  fib_geoCon H extW hV hDec
    (h2a_of_rootData _ (CanB.geoCon H) (CanB.check_spec_con H hV) hDec hD0 hD1 hD2)
    (h2b_of_cutData _ hDb) hUaF hUbF

end ConvexUnfolding.SectionI.Fib.FR
