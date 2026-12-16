module

public import ConvexUnfolding.Nets.Canonical.NominalStability
public import ConvexUnfolding.Nets.Canonical.ContactMargin
public import ConvexUnfolding.Nets.Tables.CanonicalSlotCertificate

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The actual selected-height nominal field is close to the checked slots

The baseline is the registered candidate field whose local recurrences are
kernel-certified. The actual final-height field is the unchanged Ext run.
Its selected component and fixed nominal source phase are retained exactly.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem selected_propagate_error (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference H x=some o)
    (hgeom : ∀ q, q<1797 → geometryCheck q=true)
    (c : Nat) (hc : c<3) (q : Nat) (v : Rat × Q2)
    (hv : (propagate CanB.footP (selectedHeight x o) 1 (layoutOf CanB.footP 1 CanB.e0)
      (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) (canonicalRoot c)).getD q none=some v) :
    coefficientDistance v (weightedField CanonicalData.candidateField (inputParameters x) q)≤
      1798*localError (heightError (srcN x) (srcT x)) :=
  selected_propagate_from_recurrences CanonicalData.candidateField
    candidate_actual_roots canonical_candidate_recurrences
    H x src hx o ho hgeom c hc q v hv

theorem selected_value_base_error (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference H x=some o)
    (hgeom : ∀ q, q<1797 → geometryCheck q=true)
    (q : Nat) (hq : q<1797) (k : Fin 3) :
    n1 (sub2 (CanB.valueOf CanB.footP (selectedHeight x o) nuC circumC 1 CanB.e0 q k.val)
      (CanB.valueOf CanB.footP (baseHeight 1 (inputParameters x)) nuC circumC 1 CanB.e0 q k.val))≤
        valueError (heightError (srcN x) (srcT x)) :=
  selected_value_base_from_recurrences CanonicalData.candidateField
    candidate_actual_roots canonical_candidate_recurrences
    H x src hx o ho hgeom q hq k

theorem base_value_slots (x : W) (q : Nat) (hq : q<1797) (k : Fin 3) :
    CanB.valueOf CanB.footP (baseHeight 1 (inputParameters x)) nuC circumC 1 CanB.e0 q k.val=
      nominalSlotValue (srcN x) (srcT x) q k.val := by
  have he : inputParameters x=boxParameter (srcN x) (srcT x) := by
    funext j
    rfl
  rw [he]
  exact canonical_candidate_valueOf_slots (boxParameter (srcN x) (srcT x)) nuC circumC q hq k

theorem selected_value_error (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference H x=some o)
    (hgeom : ∀ q, q<1797 → geometryCheck q=true)
    (q : Nat) (hq : q<1797) (k : Fin 3) :
    n1 (sub2 (CanB.valueOf CanB.footP (selectedHeight x o) nuC circumC 1 CanB.e0 q k.val)
      (nominalSlotValue (srcN x) (srcT x) q k.val))≤valueError (heightError (srcN x) (srcT x)) := by
  rw [←base_value_slots x q hq k]
  exact selected_value_base_error H x src hx o ho hgeom q hq k

end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.selected_value_error
