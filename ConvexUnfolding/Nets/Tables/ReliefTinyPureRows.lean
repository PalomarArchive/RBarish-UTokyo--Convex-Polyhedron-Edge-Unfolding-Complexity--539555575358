module

public import ConvexUnfolding.Nets.Tables.ReliefTinyPureBound
public import ConvexUnfolding.Nets.Tables.ReliefWindingNormalization
public import ConvexUnfolding.Nets.Tables.ReliefCoarseSlopeBounds
public import ConvexUnfolding.Nets.Tables.ReliefCoarseChart

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A normalized row of the pure tiny field differs from its flat row by at most 2⁻¹⁵⁰⁰
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Tiny
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionC.CircuitBounds ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionK.ExteriorGrid ConvexUnfolding.SectionK.ReliefPackets.Winding

private theorem row_response_bound (a x y u v : Q2) (E : Rat) (ha : Box a 1)
    (hx : Magn E (sub2 x u)) (hy : Magn E (sub2 y v)) :
    Bounded (det2 a (sub2 x y)-det2 a (sub2 u v)) (2*1*(E+E)) := by
  have haxis : Magn 1 a := ⟨zeroGrid ha.1,zeroGrid ha.2⟩
  have h := (vector_det haxis (vector_sub hx hy)).magnitude
  have eq : det2 a (sub2 x y)-det2 a (sub2 u v)=det2 a (sub2 (sub2 x u) (sub2 y v)) := by
    simp only [det2,sub2]
    grind
  rw [eq]
  exact h

theorem scaled_tiny_row (P : Nat → Q2) (N : Nat) (hN : 0<N) (e : W) (hP : FootprintAt P N)
    (hd : decode N e=true) (nu : Rat) (O : Q2) (f g : Nat) (r : Row) (hr : IsRow P N e f g r) (z : Rat)
    (hdir : Box (scale2 z r.2.2) 1) :
    let R := fun H => rowValue P H nu O N e f g (scaleRow z r)
    Bounded (R (templateLift N tinyRaw)-R (fun _ => 0)) (radius 1500) := by
  intro R
  let M := (8/(2:Rat)^768)*(3/2)
  let E := 500000*(M*M)
  let K := templateLift N tinyRaw
  have hG (q : Nat) (hq : q<1797) : Magn M (capG P K N (layoutOf P N e) q) := by
    have hh := lift_cap P N e hP hd tinyRaw (8/(2:Rat)^768) (by decide +kernel) q hq (raw_coarse_slopes q hq).2
    exact ⟨zeroGrid hh.1,zeroGrid hh.2⟩
  have hv (q : Nat) (hq : q<1797) (k : Fin 3) :
      Magn E (sub2 (nominalCorners P K nu O N e q k) (nominalCorners P (fun _ => 0) nu O N e q k)) :=
    pure_velocity P K nu O N hN e hP hd M hG q hq k
  obtain ⟨hf,hg,hi,hj,_,_⟩ := isRow_geometry P N e hP f g r hr
  have hb := row_response_bound _ _ _ _ _ E hdir (hv g hg ⟨r.2.1,hj⟩) (hv f hf ⟨r.1,hi⟩)
  exact bounded_mono _ _ _ hb (by decide +kernel : 2*1*(E+E)≤radius 1500)

theorem normalized_tiny_row (P : Nat → Q2) (N : Nat) (hN : 0<N) (e : W) (hP : FootprintAt P N)
    (hd : decode N e=true) (nu : Rat) (O : Q2) (f g : Nat) (r : Row) (hr : IsRow P N e f g r) :
    let z := 1/normalization r.2.2
    let R := fun H => rowValue P H nu O N e f g (scaleRow z r)
    Bounded (R (templateLift N tinyRaw)-R (fun _ => 0)) (radius 1500) :=
  scaled_tiny_row P N hN e hP hd nu O f g r hr (1/normalization r.2.2) (normalized_box r.2.2)

end ConvexUnfolding.SectionK.ReliefPackets.Tiny

#print axioms ConvexUnfolding.SectionK.ReliefPackets.Tiny.scaled_tiny_row
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Tiny.normalized_tiny_row
