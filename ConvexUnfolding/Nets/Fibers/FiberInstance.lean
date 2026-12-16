module

public import ConvexUnfolding.Nets.Fibers.FiberReduction
public import ConvexUnfolding.Nets.Canonical.ConBody
public import ConvexUnfolding.Nets.Heights.CoeffHeight

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# FIB specifications instantiated at CANB's frozen `geo` and HGT's coefficient height

Consumes the frozen names `CanB.geoCon H := geoData (Con.bodyData H)` and
`CanB.check_spec_con` (module `ConvexUnfolding.Nets.Canonical.ConBody`), and `Ext.coeffHeight x = 528·|x| + 1413866`
(module `ConvexUnfolding.Nets.Heights.CoeffHeight`). `extW` stays a parameter (EXT's `extWOf Reg.bodyW` needs
`Reg.bodyW`, not yet defined).

Proved:
* `fib_geoCon H extW`: for every coefficient height `H`, from VAL's `TheoremVSpec (Con.bodyData H)`
  and the prose propositions (`DecodedSpec`, `H2aSpec`, `H2bSpec`, `UaForwardSpec`,
  `UbForwardSpec` for the CON mesh at `H`), the four FIB specifications with `geo = geoCon H`
  (CANB's `check_spec_con` supplies `CheckSpec`, so it is no longer a hypothesis);
* `fib_final extW`: the same at `H = Ext.coeffHeight`, i.e. with `geo = geoCon Ext.coeffHeight`,
  which is `CanB.geo` by definition.

**Dependence on `H`.** The body is built at the closed-form height `H̄ = Ext.coeffHeight`, not at
Python's `H`. The five remaining hypotheses are statements about the body at `H̄`; their prose
proofs (FHT Theorems T, H1, H2; Lemmas 4.4, 4.5, 4.8; Proposition U; R1*) must therefore hold
for `H = H̄`, i.e. for every `H ≥ H_python` (all their thresholds are stated in terms of `L`,
`J`, `k` computed from the *same* `H`, and need `H ≥` every row coefficient height, which is
what HGT's `coeffHeight_dominates` gives under its open hypothesis `RowLibraryBound`). This
module proves nothing about that; it only fixes the form. The global geometric NP/#P
classification is **not** proved here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib

open ConvexUnfolding.SectionI.Interface

/-- The four FIB specifications at every coefficient height `H`, with CANB's frozen `geoCon H`. -/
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

/-- The four FIB specifications at `H = Ext.coeffHeight` (so `geo = CanB.geoCon Ext.coeffHeight`,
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
