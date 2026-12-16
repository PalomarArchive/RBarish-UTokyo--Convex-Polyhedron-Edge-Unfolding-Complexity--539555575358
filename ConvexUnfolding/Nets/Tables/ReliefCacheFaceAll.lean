module
public import ConvexUnfolding.Nets.Tables.ReliefUniqueFaces
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock000
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock001
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock002
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock003
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock004
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock005
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock006
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock007
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock008
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock009
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock010
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock011
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock012
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock013
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock014
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock015
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock016
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock017
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock018
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock019
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock020
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock021
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock022
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock023
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock024
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock025
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock026
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock027
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock028
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock029
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock030
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock031
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock032
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock033
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock034
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock035
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock036
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock037
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock038
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock039
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock040
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceBlock041
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem reliefcacheface_valid (a : Nat) (h : a<5254) : RecordCache.checkFace a=true := by
  by_cases s2688 : a<2688
  ·
    by_cases s1280 : a<1280
    ·
      by_cases s640 : a<640
      ·
        by_cases s256 : a<256
        ·
          by_cases s128 : a<128
          ·
            exact checkRegionReliefCacheFace0 a (by omega) (by omega)
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces1 a (by omega) (by omega))) RecordCache.representative_faces
        ·
          by_cases s384 : a<384
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces2 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            by_cases s512 : a<512
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces3 a (by omega) (by omega))) RecordCache.representative_faces
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces4 a (by omega) (by omega))) RecordCache.representative_faces
      ·
        by_cases s896 : a<896
        ·
          by_cases s768 : a<768
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces5 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces6 a (by omega) (by omega))) RecordCache.representative_faces
        ·
          by_cases s1024 : a<1024
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces7 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            by_cases s1152 : a<1152
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces8 a (by omega) (by omega))) RecordCache.representative_faces
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces9 a (by omega) (by omega))) RecordCache.representative_faces
    ·
      by_cases s1920 : a<1920
      ·
        by_cases s1536 : a<1536
        ·
          by_cases s1408 : a<1408
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces10 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces11 a (by omega) (by omega))) RecordCache.representative_faces
        ·
          by_cases s1664 : a<1664
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces12 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            by_cases s1792 : a<1792
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces13 a (by omega) (by omega))) RecordCache.representative_faces
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces14 a (by omega) (by omega))) RecordCache.representative_faces
      ·
        by_cases s2304 : a<2304
        ·
          by_cases s2048 : a<2048
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces15 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            by_cases s2176 : a<2176
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces16 a (by omega) (by omega))) RecordCache.representative_faces
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces17 a (by omega) (by omega))) RecordCache.representative_faces
        ·
          by_cases s2432 : a<2432
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces18 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            by_cases s2560 : a<2560
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces19 a (by omega) (by omega))) RecordCache.representative_faces
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces20 a (by omega) (by omega))) RecordCache.representative_faces
  ·
    by_cases s3968 : a<3968
    ·
      by_cases s3328 : a<3328
      ·
        by_cases s2944 : a<2944
        ·
          by_cases s2816 : a<2816
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces21 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces22 a (by omega) (by omega))) RecordCache.representative_faces
        ·
          by_cases s3072 : a<3072
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces23 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            by_cases s3200 : a<3200
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces24 a (by omega) (by omega))) RecordCache.representative_faces
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces25 a (by omega) (by omega))) RecordCache.representative_faces
      ·
        by_cases s3584 : a<3584
        ·
          by_cases s3456 : a<3456
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces26 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces27 a (by omega) (by omega))) RecordCache.representative_faces
        ·
          by_cases s3712 : a<3712
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces28 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            by_cases s3840 : a<3840
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces29 a (by omega) (by omega))) RecordCache.representative_faces
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces30 a (by omega) (by omega))) RecordCache.representative_faces
    ·
      by_cases s4608 : a<4608
      ·
        by_cases s4224 : a<4224
        ·
          by_cases s4096 : a<4096
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces31 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces32 a (by omega) (by omega))) RecordCache.representative_faces
        ·
          by_cases s4352 : a<4352
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces33 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            by_cases s4480 : a<4480
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces34 a (by omega) (by omega))) RecordCache.representative_faces
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces35 a (by omega) (by omega))) RecordCache.representative_faces
      ·
        by_cases s4992 : a<4992
        ·
          by_cases s4736 : a<4736
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces36 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            by_cases s4864 : a<4864
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces37 a (by omega) (by omega))) RecordCache.representative_faces
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces38 a (by omega) (by omega))) RecordCache.representative_faces
        ·
          by_cases s5120 : a<5120
          ·
            exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces39 a (by omega) (by omega))) RecordCache.representative_faces
          ·
            by_cases s5248 : a<5248
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces40 a (by omega) (by omega))) RecordCache.representative_faces
            ·
              exact RecordCache.face_of_link a (RecordCache.link_of_integer a (checkedIntegerFaces41 a (by omega) (by omega))) RecordCache.representative_faces
end ConvexUnfolding.SectionK.ReliefPackets.Winding
