module

public import ConvexUnfolding.Nets.Canonical.CanonicalX1
public import ConvexUnfolding.Nets.Canonical.WRegisteredWitness
public import ConvexUnfolding.Nets.Assembly.Strong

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

theorem w_registered_of_view_checks (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (views : Ext.x2 (Labels.mesh x) (srcN x) CanB.e0=true ∧ Strong.Exterior.x2Plus (Labels.mesh x) (srcN x) CanB.e0=true) :
    extAccOf Assembly.weakExterior x CanB.e0=true ∧ extAccOf Assembly.strongExterior x CanB.e0=true := by
  exact w_program_e0 Assembly.bodyProgram Assembly.x1Program Assembly.x1Observation Assembly.x1Observation_spec
    x src hx (Assembly.mesh x) (Assembly.body_parse x src hx) (PropW.LocalComb.srcN_pos x src hx)
    (Assembly.canonical_x1_observation (canonical_geometric_x1 Assembly.height) x src hx) views

theorem w_raw_normalizer_pos {E : W → W} (h : CanonicalSpec E) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) : 0<value (normalizerW E Kext x) := by
  rw [normalizerW_value]
  exact (countWords_pos_iff _ _).mpr (h x src hx)

theorem w_factor_on_valid {E : W → W} (h : CanonicalSpec E) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) :
    value (factorW (normalizerW E Kext) x)=
      2^(BinarySource.compileSource src).triples*value (normalizerW E Kext x) := by
  rw [factorW_value_valid _ x src hx,Nat.max_eq_right (w_raw_normalizer_pos h x src hx)]

theorem w_both_factors_pos (x : W) :
    0<value (factorW (normalizerW Assembly.weakExterior Kext) x) ∧
    0<value (factorW (normalizerW Assembly.strongExterior Kext) x) :=
  ⟨factorW_pos _ x,factorW_pos _ x⟩

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_registered_of_view_checks
#print axioms ConvexUnfolding.SectionJ.Canonical.w_raw_normalizer_pos
#print axioms ConvexUnfolding.SectionJ.Canonical.w_factor_on_valid
#print axioms ConvexUnfolding.SectionJ.Canonical.w_both_factors_pos
