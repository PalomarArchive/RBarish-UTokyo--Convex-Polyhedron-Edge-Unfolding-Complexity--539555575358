module

public import ConvexUnfolding.Nets.Fibers.FiberReduction
public import ConvexUnfolding.Nets.Canonical.ConBody
public import ConvexUnfolding.Nets.Heights.CoeffHeight

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Fiber specifications instantiated at the fixed `geo` and the coefficient height

Uses the names `CanB.geoCon H := geoData (Con.bodyData H)` and
`CanB.check_spec_con` (module `ConvexUnfolding.Nets.Canonical.ConBody`), and `Ext.coeffHeight x = 528·|x| + 1413866`
(module `ConvexUnfolding.Nets.Heights.CoeffHeight`).
`extW` is a parameter.

Proved:
* `fib_geoCon H extW`: for every coefficient height `H`, from `TheoremVSpec (Con.bodyData H)`
  and the geometric propositions (`DecodedSpec`, `H2aSpec`, `H2bSpec`, `UaForwardSpec`,
  `UbForwardSpec` for the constructed mesh at `H`), the four fiber specifications with `geo = geoCon H`
  (`check_spec_con` supplies `CheckSpec`, so it is not a hypothesis);
* `fib_final extW`: the same at `H = Ext.coeffHeight`, i.e. with `geo = geoCon Ext.coeffHeight`,
  which is `CanB.geo` by definition.

**Dependence on `H`.** The body is built at the closed-form height `H̄ = Ext.coeffHeight`, not at
Python's `H`. The five hypotheses are statements about the body at `H̄`; their
proofs (Theorems T, H1, H2; Lemmas 4.4, 4.5, 4.8; Proposition U; R1*) hold
for `H = H̄`, i.e. for every `H ≥ H_python` (all their thresholds are stated in terms of `L`,
`J`, `k` computed from the *same* `H`, and need `H ≥` every row coefficient height, which is
what `coeffHeight_dominates` gives under its hypothesis `RowLibraryBound`). This
module proves nothing about that; it only fixes the form. The global NP/#P
classification is proved in `ConvexUnfolding.Nets.Assembly.Classification`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib

open ConvexUnfolding.SectionI.Interface

/-- The four fiber specifications at every coefficient height `H`, with the fixed `geoCon H`. -/
theorem fib_geoCon (H : W → Nat) (extW : W → W)
    (hV : TheoremVSpec (Con.bodyData H))
    (hDec : DecodedSpec (fun x => meshOf (Con.bodyData H x)))
    (hH2a : H2aSpec (fun x => meshOf (Con.bodyData H x)))
    (hH2b : H2bSpec (fun x => meshOf (Con.bodyData H x)))
    (hUaF : UaForwardSpec (fun x => meshOf (Con.bodyData H x)) extW)
    (hUbF : UbForwardSpec (fun x => meshOf (Con.bodyData H x)) extW) :
    UaSpec (fun x => meshOf (Con.bodyData H x)) extW ∧
    H2aSpec (fun x => meshOf (Con.bodyData H x)) ∧
    H2bSpec (fun x => meshOf (Con.bodyData H x)) ∧
    UbSpec (fun x => meshOf (Con.bodyData H x)) extW (CanB.geoCon H) :=
  fib_con H extW (CanB.geoCon H) hV (CanB.check_spec_con H hV) hDec hH2a hH2b hUaF hUbF

/-- The four fiber specifications at `H = Ext.coeffHeight` (so `geo = CanB.geoCon Ext.coeffHeight`,
the interface's `CanB.geo`), in the exact form consumed by `Interface.reduction_from_contract`. -/
theorem fib_final (extW : W → W)
    (hV : TheoremVSpec (Con.bodyData Ext.coeffHeight))
    (hDec : DecodedSpec (fun x => meshOf (Con.bodyData Ext.coeffHeight x)))
    (hH2a : H2aSpec (fun x => meshOf (Con.bodyData Ext.coeffHeight x)))
    (hH2b : H2bSpec (fun x => meshOf (Con.bodyData Ext.coeffHeight x)))
    (hUaF : UaForwardSpec (fun x => meshOf (Con.bodyData Ext.coeffHeight x)) extW)
    (hUbF : UbForwardSpec (fun x => meshOf (Con.bodyData Ext.coeffHeight x)) extW) :
    UaSpec (fun x => meshOf (Con.bodyData Ext.coeffHeight x)) extW ∧
    H2aSpec (fun x => meshOf (Con.bodyData Ext.coeffHeight x)) ∧
    H2bSpec (fun x => meshOf (Con.bodyData Ext.coeffHeight x)) ∧
    UbSpec (fun x => meshOf (Con.bodyData Ext.coeffHeight x)) extW (CanB.geoCon Ext.coeffHeight) :=
  fib_geoCon Ext.coeffHeight extW hV hDec hH2a hH2b hUaF hUbF

end ConvexUnfolding.SectionI.Fib
