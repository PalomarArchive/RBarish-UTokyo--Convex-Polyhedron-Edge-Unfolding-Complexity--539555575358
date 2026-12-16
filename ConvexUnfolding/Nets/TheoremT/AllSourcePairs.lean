module
public import ConvexUnfolding.Nets.TheoremT.SourceOppositeAdjacent
public import ConvexUnfolding.Nets.TheoremT.SourcePairRecords
public import ConvexUnfolding.Nets.Unfoldings.SourceLevelFan
public import ConvexUnfolding.Nets.Unfoldings.FanReverse
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Every pair of source faces in the actual forward mask

Faces are indexed by height and side. The last face closes both sides.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.H2W
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionK.SourcePairs
open ConvexUnfolding.SectionJ.Development.SourceFlat
noncomputable section

theorem strict_has_no_shared (N : Nat) (P : Nat → Point Rat) (f g : Nat)
    (h : StrictAxis (face N P f) (face N P g)) : NoShared N f g := by
  obtain ⟨a,b,hin,hout⟩ := h
  intro i j he
  have pos := hin i
  have neg := hout j
  rw [corner_face N P f i,he,←corner_face N P g j] at pos
  exact (Rat.not_le.mpr neg) pos

theorem all_source_pairs (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (hbound : SectionJ.Fib.ReferenceBound x (FwdC.fwd (Labels.mesh x) x e σ β) Lay V)
    (f g : Nat) (hf : f≤2*srcN x) (hg : g≤2*srcN x) (hne : f≠g) :
    let N := srcN x
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let fi := Labels.faceInTree x M
    FwdB2.FanT (Labels.mesh x) M (fi f) (fi g) ∨
      FwdB.CertAny Lay V (AdmW 4) (fi f) (fi g) (sideGap x) (rowGap x) ∨
      FwdB.CertAny Lay V (AdmW 4) (fi g) (fi f) (sideGap x) (rowGap x) := by
  intro N M fi
  let fan := fun a b => FwdB2.FanT (Labels.mesh x) M (fi a) (fi b)
  let cert := fun a b => FwdB.CertAny Lay V (AdmW 4) (fi a) (fi b) (sideGap x) (rowGap x)
  have ordered (u v : Nat) (huv : u<v) (hv : v≤2*N) : fan u v ∨ cert u v ∨ cert v u := by
    let a := u/2
    let b := v/2
    let r := u%2
    let d := if v=2*N then r else v%2
    have hr : r<2 := Nat.mod_lt _ (by decide)
    have hd : d<2 := by dsimp [d]; split <;> omega
    have ha : a<N := by dsimp [a]; omega
    have hb : b≤N := by dsimp [b]; omega
    have uf : sideFace N r a=u := by simp only [sideFace,ha,ite_true]; dsimp [a,r]; omega
    have vf : sideFace N d b=v := by dsimp [sideFace,d,b]; split <;> (try split) <;> omega
    by_cases eq : a=b
    · have eu : 2*a=u := by dsimp [a,b] at *; omega
      have ev : 2*a+1=v := by dsimp [a,b] at *; omega
      exact Or.inl (eu ▸ ev ▸ equal_level_fan x src e σ β hfwd a ha)
    · have hab : a<b := by dsimp [a,b] at *; omega
      by_cases same : r=d
      · rw [←same] at vf
        rcases same_side_records x src e σ β hfwd Lay V hbound r a b hr hab hb with h|h
        · exact Or.inl (uf ▸ vf ▸ h)
        · exact Or.inr (Or.inl (uf ▸ vf ▸ h))
      · have different : d=1-r := by omega
        have lower : b<N := by
          apply Nat.lt_of_not_ge
          intro h
          have ev : v=2*N := by dsimp [b] at h; omega
          simp [d,ev] at same
        rw [different] at vf
        by_cases adj : a+1=b
        · have hj : a+1<N := by omega
          rw [←adj] at vf
          rcases opposite_adjacent x src e σ β hfwd Lay V hbound r a hr hj with h|h
          · exact Or.inl (uf ▸ vf ▸ h)
          · exact Or.inr (Or.inl (uf ▸ vf ▸ h))
        · have hbound' := hbound
          obtain ⟨o,_,_,href,_,_,_,_⟩ := hbound'
          obtain ⟨h0,h1,_⟩ := reference_roots _ x src hfwd.1 o href
          have aa := apart_axes N (refP o) h0 h1 (reference_descends _ x src hfwd.1 o href) a b (by omega) lower
          have sep : StrictAxis (face N (refP o) u) (face N (refP o) v) := by
            rw [←uf,←vf]
            have rh : r=0 ∨ r=1 := by omega
            rcases rh with rh|rh <;> simp only [rh,sideFace,ha,lower,ite_true,Nat.add_zero,Nat.sub_self,Nat.sub_zero]
            · exact aa.1
            · exact aa.2
          exact Or.inr (forward_source_pair x src e σ β hfwd Lay V hbound u v (by omega) hv (strict_has_no_shared _ _ _ _ sep))
  by_cases h : f<g
  · exact ordered f g h hg
  · rcases ordered g f (by omega) hf with h|h|h
    · exact Or.inl (reverse_fan _ _ _ _ h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

#print axioms all_source_pairs
end
end ConvexUnfolding.SectionK.SourceSpokes
