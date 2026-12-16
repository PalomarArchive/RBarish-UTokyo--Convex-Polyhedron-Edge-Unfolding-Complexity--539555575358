module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseBaselineData
public import ConvexUnfolding.Nets.Tables.ReliefBaseMatrices
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The support, slope and common-corner values of a baseline hat
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered

def starStart : Nat → Nat | 0 => 137 | 1 => 141 | _ => 283
def starGradient (i : Nat) := gradient rawPoint coarseRaw (F0 (starStart i))
def hasHat (i : Nat) (f : Nat × Nat × Nat) := decide (f.1=hatLabel i ∨ f.2.1=hatLabel i ∨ f.2.2=hatLabel i)

private def starCheck (fq : (Nat × Nat × Nat) × Nat) := (List.range 3).all fun i =>
  !hasHat i fq.1 || decide (starStart i≤fq.2 ∧ fq.2<starStart i+3)
set_option maxRecDepth 20000 in
private theorem stars_checked : extFaces0.zipIdx.all starCheck=true := by decide +kernel

theorem hat_range (i q : Nat) (hi : i<3) (hq : q<1797) (hh : hasHat i (F0 q)=true) :
    ∃ n : Fin 3, q=starStart i+n.val := by
  have hlen : q<extFaces0.length := by rw [lengths_ok.2.2.1]; exact hq
  have hget : extFaces0[q]?=some (F0 q) := by
    simp only [F0,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen,Option.getD_some]
  have hlist := List.all_eq_true.mp stars_checked (F0 q,q) (List.mk_mem_zipIdx_iff_getElem?.mpr hget)
  have h := List.all_eq_true.mp hlist i (List.mem_range.mpr hi)
  simp only [hh,Bool.not_true,Bool.false_or,decide_eq_true_eq] at h
  exact ⟨⟨q-starStart i,by omega⟩,by change q=starStart i+(q-starStart i); omega⟩

theorem star_data : ∀ i n a b : Fin 3, let f := F0 (starStart i+n)
    let w := Labels.labelAt f
    let g := starGradient i
    coarseRaw (w b)-coarseRaw (w a)=dot2 g (sub2 (rawPoint (w b)) (rawPoint (w a))) ∧
      (∀ j : Fin 3, j≠i → rawHat j (w a)=0) := by decide +kernel

theorem hat_sizes : ∀ i n : Fin 3, let v := gradient rawPoint (rawHat i) (F0 (starStart i+n));
    -2^144≤v.1 ∧ v.1≤2^144 ∧ -2^144≤v.2 ∧ v.2≤2^144 := by decide +kernel

end ConvexUnfolding.SectionK.ReliefPackets
