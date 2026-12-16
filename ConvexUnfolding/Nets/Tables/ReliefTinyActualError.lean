module
public import ConvexUnfolding.Nets.Tables.ReliefTinyRows
public import ConvexUnfolding.Nets.Tables.ReliefTinyPureRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Quantitative approximation of the zero-relief contact constant
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Tiny
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)
open ConvexUnfolding.SectionC.CircuitBounds ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionI.ReliefSelection
open ConvexUnfolding.SectionK.ReliefPackets.Winding

theorem actual_tiny_error (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : Output) (ho : Con.preliminary x=some o) (P : Nat → Q2) (e : W) (hN : 0<srcN x)
    (hP : FootprintAt P (srcN x)) (hd : decode (srcN x) e=true)
    (f g : Nat) (r : Row) (hr : IsRow P (srcN x) e f g r) (z : Rat) (hdir : Box (scale2 z r.2.2) 1) :
    let T := srcT x
    let N := srcN x
    let R := fun H => rowValue P H nuC circumC N e f g (scaleRow z r)
    Bounded (R (heightsAt (refH o) reliefZero)-R (templateLift N (selectedCoarse T))) (radius 1500*(1/(T:Rat))) := by
  intro T N R
  let K := templateLift N tinyRaw
  let C := templateLift N (selectedCoarse T)
  let A := heightsAt (refH o) reliefZero
  let Z := fun _ : Nat => (0:Rat)
  let τ := 1/(T:Rat)
  let S := fun H => rowValue P H nuC circumC N e f g r
  have h := tiny_row_expansion x src hx o ho P e hN hP hd nuC circumC f g r hr
  change S A=S C+τ*τ*(S K-S Z) at h
  have rz (J : Nat → Rat) : R J=z*(S J) := scale_row_value P J nuC circumC N e f g r z
  have eq : R A-R C=τ*τ*(R K-R Z) := by
    rw [rz,rz,rz,rz,h]; grind
  have ht : (1:Rat)≤(T:Rat) := by exact_mod_cast Programs.srcT_pos hx
  have hpos : 0<τ := inverse_positive _ (by grind)
  have hle : τ≤1 := by
    have h := (inverse_bound (T:Rat) 1 (by decide) (Or.inl ht)).2
    rwa [show (1:Rat)/1=1 by decide +kernel] at h
  have htau : Bounded τ τ := ⟨by grind,Rat.le_refl⟩
  have pure := scaled_tiny_row P N hN e hP hd nuC circumC f g r hr z hdir
  have hsq : Bounded (τ*τ*(R K-R Z)) (τ*τ*radius 1500) :=
    bounded_mul _ _ _ _ (bounded_mul _ _ _ _ htau htau) pure
  rw [show R (heightsAt (refH o) reliefZero)-R (templateLift N (selectedCoarse T))=τ*τ*(R K-R Z) from eq]
  apply bounded_mono _ _ _ hsq
  have hle' := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt hpos)
  have hh := Rat.mul_le_mul_of_nonneg_right hle' (Rat.le_of_lt (radius_pos 1500))
  change τ*τ*radius 1500≤radius 1500*τ
  grind

theorem constant_nonzero_of_record (U Y G M : Rat) (s : Rat) (hs : 0<s)
    (hrecord : Bounded (G+Y) (radius 1000*s))
    (hactual : Bounded (U-Y) (radius 1500*s))
    (hgap : G< -(radius 900*s) ∨ radius 900*s<G)
    (hn : U=M*(0:Rat)) : False := by
  have hsum := bounded_add _ _ _ _ hrecord hactual
  have hsmall : radius 1000+radius 1500<radius 900 := by decide +kernel
  have ht := Rat.mul_lt_mul_of_pos_right hsmall hs
  rcases hsum with ⟨h1,h2⟩
  rcases hgap with h|h <;> grind

#print axioms actual_tiny_error
end ConvexUnfolding.SectionK.ReliefPackets.Tiny
