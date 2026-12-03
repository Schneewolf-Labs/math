import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def c1037M : Machine 4 := unpackMachine4 3586337587
noncomputable def c1037tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2edb8000201c36e0000807126a6af8dc6dda9abe371786a6af8dc00080026ab2526a6af8dc0000000040000026af1006dc80026a72f26a6af8dc
noncomputable def c1037tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6de49abdb1652926af6c5bca49abdb1712926af6c5949a04d6ef6f268135bbd00015788805b768000ba55e1a0002e971268135bbd
noncomputable def c1037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c1037tll c1037tlr
noncomputable def c1037trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb6e04d5e4c0458000483000004d5e4e4db81357930008000162800226af58a936e0025b548bc00096d56dc80000e0ae438000483
noncomputable def c1037trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11604d70feedbd5f1937c36f57c64dc8bc55f19376de557c64dd78955f193794a557c64def2955f1937c4a557c64de4dbd5f1937
noncomputable def c1037tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3357457733523) c1037trl c1037trr
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617364186821) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26a9abc0048000), (unpackWindows 18 3 5 0x8bc61b7bb6f26dd78936f2c4a5794a5292f0d6ddb8936f26ca4d0116db900020000), c1037t⟩
theorem c1037tll_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tll.values = true := by
  decide +kernel
theorem c1037tlr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tlr.values = true := by
  decide +kernel
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c1037tll c1037tlr (by decide +kernel) c1037tll_closed c1037tlr_closed
theorem c1037trl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trl.values = true := by
  decide +kernel
theorem c1037trr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trr.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3357457733523) c1037trl c1037trr (by decide +kernel) c1037trl_closed c1037trr_closed
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617364186821) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 3586353587
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33d3c0703d0c04001c0073010ff00fcc3f33c000003c03f033fc
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccfcfcccf30fccff3cfcb0f20fc8032c3f73fd03c8c33
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 3586393587
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd33ff40f01300f4c0fd00ff00ffc000000fc0003f00001
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0ff30ffcc30cf0c3cc03f300fc80ff20c0cc33f3
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 4875841587
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc32c0000e08002000058a00011788804045c6b2d615e971acb5848bc2635930d2f098d64c30cb000989c00000000400000262f100000800262b00000002201
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17a58131c575e1804c6b6c0458000483000004c5e4c0458131c3f22f498d572b4bd26355ca5e180002c988bc0009646d2f000259199638000483
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 576910730) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2635026298bc0048000), (unpackWindows 10 3 5 0x34bd117ad2f045e30cb2f0c5e96022c0020000), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 576910730) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 4879041587
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa3280000e08002000058a00011788804045c732b515d971ccad448ba2639930b2e898e64c28ca000989c00000000400000262f100000800262b00000002201
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17460131cd35d9604c699c00001317935d18000289c0458131a3fb2ec98e5729943800048322e8002591acba000964622ec98e57280458000483
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 576910730) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2639026298bc0048000), (unpackWindows 10 3 5 0x2cbb1176a32965d08ba2e8c5d96022c0020000), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 576910730) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 4888641587
noncomputable def c1042tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0400010c0073001303f00ffc000000fc0003f0cffc
noncomputable def c1042tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff2303c803f230fc8003203c043f01cfc04c032
noncomputable def c1042tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c1042tll c1042tlr
noncomputable def c1042trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f3cc0cc03f30cfcccfce30038c0ce30f383033
noncomputable def c1042trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c30cf0ffcf3ff3cc03f30cf
noncomputable def c1042tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1042trl c1042trr
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1042t⟩
theorem c1042tll_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tll.values = true := by
  decide +kernel
theorem c1042tlr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tlr.values = true := by
  decide +kernel
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c1042tll c1042tlr (by decide +kernel) c1042tll_closed c1042tlr_closed
theorem c1042trl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042trl.values = true := by
  decide +kernel
theorem c1042trr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042trr.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1042trl c1042trr (by decide +kernel) c1042trl_closed c1042trr_closed
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 4891841587
noncomputable def c1043tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c040ffc0fff000010c3f003fc000000fc0003f033fc
noncomputable def c1043tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xce00fc80ff2300380f320c0c803320ccc83f32
noncomputable def c1043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1043tll c1043tlr
noncomputable def c1043trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c0cc30f33c3cccfce00f38c3ce03f383033
noncomputable def c1043trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00f3c33cf03f3cfff33cfcc0ff30ffcc30cf
noncomputable def c1043tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1043trl c1043trr
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1043t⟩
theorem c1043tll_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tll.values = true := by
  decide +kernel
theorem c1043tlr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tlr.values = true := by
  decide +kernel
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1043tll c1043tlr (by decide +kernel) c1043tll_closed c1043tlr_closed
theorem c1043trl_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043trl.values = true := by
  decide +kernel
theorem c1043trr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043trr.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1043trl c1043trr (by decide +kernel) c1043trl_closed c1043trr_closed
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 4895041587
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0e30c380ff2030c803f230038000103c0400fc000000fc0033f00032
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c30cf0fccc03f30f33c30330f0ccc3ce30338ccce33f383333
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 4907841587
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2000058a000898bd62800045e2201936a0000e0acda8000382b36a002627000200098ac00000000400000262f100936a00262700000002201
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d9a04c655c0000131793011604c6cfdb26813195722ec0025b19b5380004835d9a0002a9a4d900096c6b3640025b180458000483
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1865760639654) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298bc0048000), (unpackWindows 10 3 5 0x8bb59b5936b66ca4d92ecd6c9a022c0020000), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1865760639654) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 4911041587
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3fe300f8c0fe00fc80032300c80ff2000040ffc33ff000fc000000fc0303f00f01
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcc33f300f0c33c33cf0ffcf33f303fcc03f30c0cf30330cfcf3ff3
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 4920641587
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc833c10ff040032000040f01000000fc0003f030c1
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00fcc30cf0cf3ccffe300f8c0fe30ff83033
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 4923841587
noncomputable def c1048tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c830f2000040f01000c83ffc3fff000fc000000fc0f03f3fffc
noncomputable def c1048tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ef00f83ff23ffcbfff23cfcbf3f2fc3c803f20cfc80ff2
noncomputable def c1048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1048tll c1048tlr
noncomputable def c1048trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f30c0cf303300fcc0ffe33ff8c3fef03f803fef0ffbcffe
noncomputable def c1048trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff3cf03f3c3fcffc33c33cffc03c30cf3c33cf3cf
noncomputable def c1048tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c1048trl c1048trr
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1048t⟩
theorem c1048tll_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tll.values = true := by
  decide +kernel
theorem c1048tlr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tlr.values = true := by
  decide +kernel
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1048tll c1048tlr (by decide +kernel) c1048tll_closed c1048tlr_closed
theorem c1048trl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048trl.values = true := by
  decide +kernel
theorem c1048trr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048trr.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c1048trl c1048trr (by decide +kernel) c1048trl_closed c1048trr_closed
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 4927041587
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff2300f80f01000c803f200ff00ffc000000fc0003f00001
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0ff30ffcc30cf0c3cc03f330ff8cffe0c0cc33f3
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 6146305587
noncomputable def c1050tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fc0004cfc03f30fc0ff03c0cf030c000000c03300fc0
noncomputable def c1050tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f230c833203cb30d00c8f010c073010c37032
noncomputable def c1050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c1050tll c1050tlr
noncomputable def c1050trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcf0f3fccc0f333cc333ccccc3300cf033f0ccf33
noncomputable def c1050trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3f30f3c3cc0f003f00f0c3c0cf
noncomputable def c1050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1050trl c1050trr
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1050t⟩
theorem c1050tll_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tll.values = true := by
  decide +kernel
theorem c1050tlr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tlr.values = true := by
  decide +kernel
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c1050tll c1050tlr (by decide +kernel) c1050tll_closed c1050tlr_closed
theorem c1050trl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050trl.values = true := by
  decide +kernel
theorem c1050trr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050trr.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1050trl c1050trr (by decide +kernel) c1050trl_closed c1050trr_closed
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 11307841587
noncomputable def c1051tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320ff00010c04cfc00003c003f3cfc
noncomputable def c1051tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf2f0c833203cbcf2
noncomputable def c1051tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1051tll c1051tlr
noncomputable def c1051trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccf3e30fbc3e0cfbf3e
noncomputable def c1051trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf3fccc0ff03fccf
noncomputable def c1051tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1051trl c1051trr
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1051t⟩
theorem c1051tll_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tll.values = true := by
  decide +kernel
theorem c1051tlr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tlr.values = true := by
  decide +kernel
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1051tll c1051tlr (by decide +kernel) c1051tll_closed c1051tlr_closed
theorem c1051trl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051trl.values = true := by
  decide +kernel
theorem c1051trr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051trr.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1051trl c1051trr (by decide +kernel) c1051trl_closed c1051trr_closed
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 15106241587
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4f3fc3fff000fc000000fc03c0f0f0fc
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc30ff0cffc3033000c803f203fc803f3
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 16386249587
noncomputable def c1053tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fcff0303c03f03c0cf000c00003000c300fc0
noncomputable def c1053tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430dcc04f01fc04c01f0040013ff3ffcc004301
noncomputable def c1053tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1053tll c1053tlr
noncomputable def c1053trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2c0c80f2c3c8fcdff34ccd3c37f0df334032
noncomputable def c1053trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fc3ffcffcff3ffcc3f333cfcf3cfccc3f
noncomputable def c1053tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1053trl c1053trr
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1053t⟩
theorem c1053tll_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tll.values = true := by
  decide +kernel
theorem c1053tlr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tlr.values = true := by
  decide +kernel
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1053tll c1053tlr (by decide +kernel) c1053tll_closed c1053tlr_closed
theorem c1053trl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053trl.values = true := by
  decide +kernel
theorem c1053trr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053trr.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1053trl c1053trr (by decide +kernel) c1053trl_closed c1053trr_closed
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 16386257587
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8bcd5f093192f357c24c40000002201000157888057960000b2500080026ab179626af8580000000040000026af10065880026a732cb0000201
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x458135cbfcc9604d72fc0458000483000004d5e4f2cb013579300089abd62979926af5c292f2002595596200003820008000162ac438000483
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600355935829) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26a9abc0048000), (unpackWindows 10 3 5 0x24bc9179cb2cbcc9796664b0116cb100020000), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600355935829) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 16386273587
noncomputable def c1055tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff03fc03f30fccff33c03f03cc00000cc00f03fc0
noncomputable def c1055tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc34f0d3037c0d0c373013c07c01c004c010c07f01
noncomputable def c1055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1055tll c1055tlr
noncomputable def c1055trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3303cf3f2c3c83f2c0cc032c0c8fcd3337ccdff340f2
noncomputable def c1055trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fc3ffcfff03f30fcff30fcf3f3ffcf0ff
noncomputable def c1055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1055trl c1055trr
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1055t⟩
theorem c1055tll_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tll.values = true := by
  decide +kernel
theorem c1055tlr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tlr.values = true := by
  decide +kernel
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1055tll c1055tlr (by decide +kernel) c1055tll_closed c1055tlr_closed
theorem c1055trl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055trl.values = true := by
  decide +kernel
theorem c1055trr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055trr.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1055trl c1055trr (by decide +kernel) c1055trl_closed c1055trr_closed
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 16386289587
noncomputable def c1056tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f03c3c0ccf03f3c000f0303c0000003c003f000c3c
noncomputable def c1056tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0d3f034330d3cc34f00d000040f010c0343c0d
noncomputable def c1056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c1056tll c1056tlr
noncomputable def c1056trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc03f203fc830333ff3400323c334fccd3cf340c32
noncomputable def c1056trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff033fc3cff0cffc00ff0fccc00f300fcc30ff
noncomputable def c1056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c1056trl c1056trr
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1056t⟩
theorem c1056tll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tll.values = true := by
  decide +kernel
theorem c1056tlr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlr.values = true := by
  decide +kernel
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c1056tll c1056tlr (by decide +kernel) c1056tll_closed c1056tlr_closed
theorem c1056trl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trl.values = true := by
  decide +kernel
theorem c1056trr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trr.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c1056trl c1056trr (by decide +kernel) c1056trl_closed c1056trr_closed
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 16386297587
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc34f30d0fc34fc0d030343c0d0cc34300d03c04000d033f0000003f0000fc00004f00d
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc3cff0cffc03f30cccc3f330c3fc303300fc80ff2000c8fccd3cf34ffcd030c83c33
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 16386329587
noncomputable def c1058tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f3cfcff03c3c03f03c0cf00cc00003c00f300fc0
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dcc04f01fc07001f007ffccff0ffc0004301
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1058tll c1058tlr
noncomputable def c1058trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f200cb03203cbcfd3ff7f3dccf4f3d33f7ffd
noncomputable def c1058trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff330ff3f330cc3f33fcccff
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1058t⟩
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tll.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tlr.values = true := by
  decide +kernel
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058trl.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058trr.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 16386337587
noncomputable def c1059tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4fffcffff3c0fc000000fc0003f03ffc
noncomputable def c1059tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff433fd3cff4f0fd03c04f03dfc0f7f0fd
noncomputable def c1059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258049) c1059tll c1059tlr
noncomputable def c1059trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cc0ff20c0cfc0323fff7fffd000c803f2
noncomputable def c1059trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffc33ff3cfcff3f30c3fc0fff
noncomputable def c1059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1059trl c1059trr
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1059t⟩
theorem c1059tll_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tll.values = true := by
  decide +kernel
theorem c1059tlr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tlr.values = true := by
  decide +kernel
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258049) c1059tll c1059tlr (by decide +kernel) c1059tll_closed c1059tlr_closed
theorem c1059trl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059trl.values = true := by
  decide +kernel
theorem c1059trr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059trr.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1059trl c1059trr (by decide +kernel) c1059trl_closed c1059trr_closed
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 16386353587
noncomputable def c1060tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff0ffc33f3cfc0ff3fc003f33c000003c03f030fc
noncomputable def c1060tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3df0f433dccf73013c07c0100070010c07f01
noncomputable def c1060tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1060tll c1060tlr
noncomputable def c1060trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30fcb3f230cf03203cbffdf3f4ffd00cb0f2
noncomputable def c1060trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffcc3ff0fcff30fcf3f3ffcccff
noncomputable def c1060tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1060trl c1060trr
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1060t⟩
theorem c1060tll_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tll.values = true := by
  decide +kernel
theorem c1060tlr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tlr.values = true := by
  decide +kernel
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1060tll c1060tlr (by decide +kernel) c1060tll_closed c1060tlr_closed
theorem c1060trl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060trl.values = true := by
  decide +kernel
theorem c1060trr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060trr.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1060trl c1060trr (by decide +kernel) c1060trl_closed c1060trr_closed
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 16386369587
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f433fd3c0f4000103c0430fd03ff003fc0cff000fc000000fc00c3f03ffc
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff03fcc30ff0cffc0ff20c0cc00320fff4fffd00fc803f3
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 16386393587
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff4f03d3c3f40001000000fc0003f00f01
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc30ff0cffc3033000c803f203fc803f3
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 17669441587
noncomputable def c1063tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3c0fc30ff3c3fcf00f000fc00003c00003f00c0fc
noncomputable def c1063tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f203c040032f00c8000133ff3cffc0fff0f001
noncomputable def c1063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1063tll c1063tlr
noncomputable def c1063trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f33ff383033cc0ccf3ce3c038f0ce0cf383fce
noncomputable def c1063trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0c3fc33ff03ffc3ff30cfccf3f303fccfff3
noncomputable def c1063tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1063trl c1063trr
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1063t⟩
theorem c1063tll_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tll.values = true := by
  decide +kernel
theorem c1063tlr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tlr.values = true := by
  decide +kernel
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1063tll c1063tlr (by decide +kernel) c1063tll_closed c1063tlr_closed
theorem c1063trl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trl.values = true := by
  decide +kernel
theorem c1063trr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trr.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1063trl c1063trr (by decide +kernel) c1063trl_closed c1063trr_closed
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 17679041587
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2000058a000898bd62800045e22019b260000e0aac98000382ab26002627000200098ac00000000400000262f1009b2600262700000002201
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x655804c6b3d95600009a7011604c66fd7360131acf0116000120c00001317939b2a002591aaca800964664ce000120d73600009a7
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599550629446) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298bc0048000), (unpackWindows 10 3 5 0x2acacd95ab27364c8b9b2ac5cd8022c0020000), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599550629446) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 17685441587
noncomputable def c1065tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcfcf00fcf3f3c3c0cf003c00003c030f0f3c
noncomputable def c1065tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0ef3c83f2ffc8332fcc80320004301f0c80f2
noncomputable def c1065tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1065tll c1065tlr
noncomputable def c1065trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33ccff3303cffce30cfccefc38cce3f3bc33
noncomputable def c1065trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcfcc3f3fcfff3f0fc0ff
noncomputable def c1065tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1065trl c1065trr
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1065t⟩
theorem c1065tll_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tll.values = true := by
  decide +kernel
theorem c1065tlr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tlr.values = true := by
  decide +kernel
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1065tll c1065tlr (by decide +kernel) c1065tll_closed c1065tlr_closed
theorem c1065trl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065trl.values = true := by
  decide +kernel
theorem c1065trr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065trr.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1065trl c1065trr (by decide +kernel) c1065trl_closed c1065trr_closed
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 17691841587
noncomputable def c1066tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30100c8ffcfff000133f3cfc00003c003f03fc
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e3c3800e303bc0ef3c83f20ccbf3203cbff2
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1066tll c1066tlr
noncomputable def c1066trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fccf33fccccf3ff38c33333bcce3f3bc33
noncomputable def c1066trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3cfff3fffccc3ff0fccff
noncomputable def c1066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1066trl c1066trr
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1066t⟩
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tll.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tlr.values = true := by
  decide +kernel
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066trl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066trl.values = true := by
  decide +kernel
theorem c1066trr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066trr.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1066trl c1066trr (by decide +kernel) c1066trl_closed c1066trr_closed
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 17695041587
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf038ff2ffcbcf203c8cf20fc8032000430133f00000f000fcf3f3c32
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3cfff3ff3ffc3f0fccc3f30cfcce3f3bfcef0cc33f
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 17707841587
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbc3e00cbc3203cbcfc00040fc00003c033f0301
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3f33fc3ff30cfc33f3f8ffefff83f3
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 17711041587
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e33f80f200cbc320fcbcfc00040fc00003c033f0301
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 17717441587
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203c8301fff000100cbcfc0ff00fc00003c033f0ffc
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff0fccc3f0fffffe30cfcfef0f8cfe3ffbc33
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 17723841587
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbc3e00cbc3203cbcfc00040fc00003c033f0301
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30fccff0ffcc33f0ccffef3f83fefff83f3
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 17727041587
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbc3e00cbc3203cbcfc00040fc00003c033f0301
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc330fcfffef3f8ffe30ccc3f
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 18946241587
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc830100c80f233f3cfc00003c003f0001
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0cc3f330fccff
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 22786257587
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fcc3303c83f20fcc3cd00340cd00040000f000fc0c04032
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 22786337587
noncomputable def c1075tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1bb68000da5cfda00036940000002201db760000807edd800020100017788805bb6a6ef8ec9fda9bbe3b1bb20009b9c0000000040000026ef10000080026eb33f6a6ef8ec
noncomputable def c1075tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfb760025b7499f80096dd9ce777c7f57339ddf1fd5266777c7f576d9ddf1fd5fb6777c7f5673fa6ef6c59fda04df6f5b3fa6ef6c5ccfe9bbdb15b39ddf1fd5
noncomputable def c1075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 577756333) c1075tll c1075tlr
noncomputable def c1075trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6ec80000e08002000058acce6f8d67f4999be359fd0132f8d67f7ed9be359fd6ce6f8d67f404c8137ff59fdaf8d67b73f6be359eddb66f8d67f6739be359fd
noncomputable def c1075trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x267f77c6adc0458137ebf6cff77c6ade73fddf1ab7ccff77c6adfedd8137793db7777c6adc0000137793d90e000120c0458000483db7604dde4feddddf1ab7
noncomputable def c1075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 577697162) c1075trl c1075trr
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1904480573933) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x137bbe29bbc0048000), (unpackWindows 19 3 5 0x4cff33fce7f6cfff6ef6dd8099266799ce739b673fb67b6cf3f6cfed6edadd900020000), c1075t⟩
theorem c1075tll_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tll.values = true := by
  decide +kernel
theorem c1075tlr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tlr.values = true := by
  decide +kernel
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 577756333) c1075tll c1075tlr (by decide +kernel) c1075tll_closed c1075tlr_closed
theorem c1075trl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trl.values = true := by
  decide +kernel
theorem c1075trr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trr.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 577697162) c1075trl c1075trr (by decide +kernel) c1075trl_closed c1075trr_closed
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1904480573933) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 24107841587
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f80f200cbc320fcbcfc00040fc00003c033f0301
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff0fccc3f0fffffe30cc3fe33fbcfe3ffbc33
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 3650249527
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0f230cc03203370cd03cb301c00430100f000003030c00004f01
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 4930249527
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc070010c0403c00000c0c300001
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0f230cf03203370cd00c80f2
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 16450249527
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3301c007c010c0403c00000c0c300001
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cb0f230cc032fc040cdc337032
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 17730249527
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0430dcc070010c04f01c0f3cc000f30c000000c03300001
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330ff0f2f0c80f230ccccdf3340cd3c37f0dc334032
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 1093449587
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c80ce30cc3c1000003c00040cd
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 1096649587
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320338c330f0400d000003c00040cd
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 1099849587
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e0338c330f040cd000003c0004032
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 1109449587
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340010f040cd0cf00fc000030000f03fc
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fccc330cc80ce0f38f33
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 1128649587
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc130043c1cf04001000300000f3001
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c3f8c3303cf03203370cd00c80fe
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 1131849587
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8fcdff37ccd0334ccd0f340010ff33fc03f000000f303cc3f03c1
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3f33fcccf3f0cc0f3f3cfffe0ff8ffe33f8c3ef0f80fef3f8c33
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 2421465207
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3301c004c010c070c000030000300001
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3c803e30cf03203370cd00c80f2
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 15221465207
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c004301cc070c00003c000300001
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3c803e30cf03203370cd00c80f2
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 17781465207
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc34f0dfc073013c0430dc007cc000070c000000c03300301
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330ff03ec3c803e30cc032f0c8ccd03370cdf3340f2
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 1090289207
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33230ccf3303343cd00003000004032
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 2370297207
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0f230cf032c33403203c8f010c07301c004000c00000130040cd
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 3650297207
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c0f2c334032c3cb3013c0700100000010c040cd
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 4930297207
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f03c8032c0cb0f203373013c0700100000010c070cd
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 6213497207
noncomputable def c1094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f03330cf0f200c80f2c0380cd3c04cc10c040000007001cc070cd
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1094t⟩
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  decide +kernel
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 6245497207
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x373013c04cc1c004c010000c000004301
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f03ec0ccc33c0c80f203370cd00cb0f2
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 8770297247
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c80f230cc301000000c00040cd
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 8770297447
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc04c010c04001000003cc0f3001
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0f230cf03203370cd00c80f2
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 12613497207
noncomputable def c1098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f003803330cc0cd00c8301000000103040f2
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1098t⟩
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  decide +kernel
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 12645497207
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f00cc0f200f8c3303340c100340010000c000c04032
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 15170297207
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fc0cd00c80f20c0400d0003c000004c0d
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 16450297207
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0f230cf032c33403203cbf01cc04f01f00400000070010c040cd
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 17730297207
noncomputable def c1102tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6265193d000800264b40004a3263100012b498c58fa800991d000000004000000002201000004c9846afa800991d
noncomputable def c1102tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x18995a4f58fada5193dabeb69464f6afac65193dabea99464f4006465193d63eb19464f40065a5193d
noncomputable def c1102tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1716550703421) c1102tlll c1102tllr
noncomputable def c1102tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x31e04cad558fada5693dabeb695a4f6afac65693dabea995a4f4006465693d63eb195a4f40065a5693d
noncomputable def c1102tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x180025f2aafa800038200080001629f57cad2b55031f28cad55f57ca32b55031f2b4ad558fa8000382
noncomputable def c1102tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153793137493) c1102tlrl c1102tlrr
noncomputable def c1102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1716550723901) c1102tll c1102tlr
noncomputable def c1102trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x196945f298fac6517caabeb1945f2aafaa6517caabea0025f2800626517ca63ea9945f2800646517ca
noncomputable def c1102trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x196959f298fac6567caabeb1959f2aafaa6567caabeb6945f2800626567ca63ea9959f2800646567ca
noncomputable def c1102trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1716605229002) c1102trll c1102trlr
noncomputable def c1102trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x31f28cab1c0c78132ac77d5e04cab1c0c78000aa7abeb6959f29f5380004830116000120df578000aa7
noncomputable def c1102trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d5f2b4a36df57ca328db031f2b4a36df5781328db031f2b4ab1df57cad2ac7031e04ca36c0c7ca328db
noncomputable def c1102trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153869683399) c1102trrl c1102trrr
noncomputable def c1102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1716605249482) c1102trl c1102trr
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1716510562250) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1695a32b265695a528c80995a518ca299440048000), (unpackWindows 7 3 5 0x157d58fabeaf031e00300020000), c1102t⟩
theorem c1102tlll_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tlll.values = true := by
  decide +kernel
theorem c1102tllr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tllr.values = true := by
  decide +kernel
theorem c1102tll_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1716550703421) c1102tlll c1102tllr (by decide +kernel) c1102tlll_closed c1102tllr_closed
theorem c1102tlrl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tlrl.values = true := by
  decide +kernel
theorem c1102tlrr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tlrr.values = true := by
  decide +kernel
theorem c1102tlr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153793137493) c1102tlrl c1102tlrr (by decide +kernel) c1102tlrl_closed c1102tlrr_closed
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1716550723901) c1102tll c1102tlr (by decide +kernel) c1102tll_closed c1102tlr_closed
theorem c1102trll_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trll.values = true := by
  decide +kernel
theorem c1102trlr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trlr.values = true := by
  decide +kernel
theorem c1102trl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1716605229002) c1102trll c1102trlr (by decide +kernel) c1102trll_closed c1102trlr_closed
theorem c1102trrl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trrl.values = true := by
  decide +kernel
theorem c1102trrr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trrr.values = true := by
  decide +kernel
theorem c1102trr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153869683399) c1102trrl c1102trrr (by decide +kernel) c1102trrl_closed c1102trrr_closed
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1716605249482) c1102trl c1102trr (by decide +kernel) c1102trl_closed c1102trr_closed
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1716510562250) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 2373513207
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333400cd30337330100c0433010330430013330000013030000003000000c0033033001
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc3f300f0cc3f333300ccc33330c03c3033333c8030e303c80032300c800f2033cb3033
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 3653513207
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccc10f3040cc1c0c04c301c330700013000700c00000000c0000040301
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3330c03c033330c383033c0ccf00f200c3b0032c03340032003cb030e
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 4933513207
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032003c8cccd303340ccd000c80301033040cc00000000c00000400cd
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fccccc300fcc03f303300ccc030e033c8ccf20c0cc3333
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 6213513207
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc1c3304ccc10c307030130c040cc1300040001c000400c0000030000c03000301
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fc0cccc3330c0ccc30e300cc033300c3b00f23003b0032c03340032003cb030e
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 10053513207
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x320cc80cd003430d0f340010c040c000003000f000c1
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f33ccff33c3cc330ccc30e0fc800e00ccf33
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 11333513207
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc80f203343cd00c80010c040c000003000f000c1
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cff3303cf0f0cccf33003830e30cccf3
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 12613513207
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc803203343cd0cc80010c040c000003000f000c1
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c30f003cc0f3c3cf3333ccc330c380330cccff3
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 15173513207
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03400c103304000d0030000010000030003c0000301
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f0c0cc0333000fc030e000c800f2000380033
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 16453513207
noncomputable def c1111tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x301c0c07c001c0004c0013c0040cc0c330000c0000030000c03000001
noncomputable def c1111tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cdf033400cd0f304fcc1c03370cc133304f0c1f0c0430c103307ccc1
noncomputable def c1111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c1111tll c1111tlr
noncomputable def c1111trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ec0c38c00e033cb0cf2f003bc032003c80032c33343ccdc00cb00f2
noncomputable def c1111trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033f0ccfc303f0ccccf33300cff033330ccf3033f0c38303300ccfc333
noncomputable def c1111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c1111trl c1111trr
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3c3f0cc00), c1111t⟩
theorem c1111tll_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tll.values = true := by
  decide +kernel
theorem c1111tlr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tlr.values = true := by
  decide +kernel
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c1111tll c1111tlr (by decide +kernel) c1111tll_closed c1111tlr_closed
theorem c1111trl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trl.values = true := by
  decide +kernel
theorem c1111trr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trr.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c1111trl c1111trr (by decide +kernel) c1111trl_closed c1111trr_closed
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 17733513207
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf032fc0c8f0cdfc334003200c040cc10000000c00000400cd
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfc303ffc0fc333f0c0cff0333c3cbf0f200c380333
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 19013513207
noncomputable def c1113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0c040c103343c000003000300001
noncomputable def c1113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x380f20fc80320f34fcdff34332
noncomputable def c1113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1113tll c1113tlr
noncomputable def c1113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf3330cfc330ccff33
noncomputable def c1113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c1113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1113trl c1113trr
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1113t⟩
theorem c1113tll_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tll.values = true := by
  decide +kernel
theorem c1113tlr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tlr.values = true := by
  decide +kernel
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1113tll c1113tlr (by decide +kernel) c1113tll_closed c1113tlr_closed
theorem c1113trl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113trl.values = true := by
  decide +kernel
theorem c1113trr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113trr.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1113trl c1113trr (by decide +kernel) c1113trl_closed c1113trr_closed
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 22853513207
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc80f203343cd00c80010c040c000003000f000c1
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcff330fcf3f0cccf33003830e30cccf3
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 1096713207
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc000e00c3830330330400cd000000001003040032
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 2379913207
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3203334cccd00337330103304c0cdcc00400010c004c0c000000c000333003301
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03c3333ccccf300fcc0cc030e0c0cc0cf2003c8c0f2333c80333
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 15179913207
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd03304000d0c03400010000030003c00000c1
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc0333000fc0033003c8000e00c383033
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 2383113207
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc000f00338303300ccc00cd000c80cc100000000100f04030e
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 8783113207
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc380ce00c833200383c10334001000030003043cd
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf3fcc00f0c3c0f333cc33300ccc333ccc3f3
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 15183113207
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33403c10003400c1000003000000040cc1
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0333003cc003300038030e003383033
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 1109513207
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc30e30ccf330cc83cd00c80c10000001033400e
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 1112713207
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc30e30ccf330cc83cd00c80c10000001033400e
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 1125513207
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340c1003430d3300fc00000c003c00001
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3333ccccf30cf803300c833200f8c33
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 1128713207
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd033343cc1cf30400cd0c30730c1000000001cc0040cc1
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf303300ccc333300cf8c33e000c8c032300f83033
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part014
