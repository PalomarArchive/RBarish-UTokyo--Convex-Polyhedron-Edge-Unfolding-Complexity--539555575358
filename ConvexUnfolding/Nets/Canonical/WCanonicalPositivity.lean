module

public import ConvexUnfolding.Nets.Canonical.WRegisteredPositivity
public import ConvexUnfolding.Nets.Canonical.WViewChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Positivity at the actual registered weak and strong exterior programs

Each parsed source has an accepted exterior word of the required length.
Hence its raw normalizer is positive even before applying the registered
factor program. The factor program itself is positive on every input.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionH.Reduction.Normalizer ConvexUnfolding.SectionH.Reduction.Programs
open ConvexUnfolding.TargetRuntime.BinaryArithmetic ConvexUnfolding.CountingBridge
open ConvexUnfolding.SectionH.Reduction.Geometry

theorem w_registered_e0 (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    extAccOf Assembly.weakExterior x CanB.e0=true ∧ extAccOf Assembly.strongExterior x CanB.e0=true :=
  w_registered_of_view_checks x src hx (w_canonical_view_checks x src hx)

theorem w_registered_canonical :
    CanonicalSpec Assembly.weakExterior ∧ CanonicalSpec Assembly.strongExterior :=
  ⟨fun x src hx => ⟨CanB.e0,CanB.e0_length,(w_registered_e0 x src hx).1⟩,
    fun x src hx => ⟨CanB.e0,CanB.e0_length,(w_registered_e0 x src hx).2⟩⟩

theorem w_both_raw_normalizers_pos (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    0<value (normalizerW Assembly.weakExterior Kext x) ∧ 0<value (normalizerW Assembly.strongExterior Kext x) :=
  ⟨w_raw_normalizer_pos w_registered_canonical.1 x src hx,w_raw_normalizer_pos w_registered_canonical.2 x src hx⟩


end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_registered_e0
#print axioms ConvexUnfolding.SectionJ.Canonical.w_registered_canonical
#print axioms ConvexUnfolding.SectionJ.Canonical.w_both_raw_normalizers_pos
#print axioms ConvexUnfolding.SectionJ.Canonical.w_both_factors_pos
