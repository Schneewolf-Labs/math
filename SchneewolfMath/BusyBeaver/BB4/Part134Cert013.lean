import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c1043M : Machine 4 := unpackMachine4 22657571237
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30200c0b03023c3f400c1c0307f0fd3cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f3c3cff0f33cccc3333ccccff3333f0cc3c33cf0cccc33030cf0c33f30cffc33
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246530) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246530) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 22657571257
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f43c103f4cfdff303cc3f30ff000c03f0ffc00c1
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc3023ff7ffd00cff33
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 22657571337
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdff303cc3f300c13c33c0c0c3000c00c03303033f0c
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033fff430230cff33
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 22657571357
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd3cf7f3d0f04301030433d3f33ccc0f300cc00c00f03333fcc
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330cc0023ff7ffd0c08f33
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 22657571397
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc080333ff4cfdf3f7ffd0f07fcc03043cc00c03f03f300fd
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 22657571437
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x304cfd3ff3cfc0ff3ffcfcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc3023ff7ffd00cff33
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 22657571457
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffcf3f0fcf3330cfc33fccc30233f7cfdfff00300ff0ffc0304033
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 22657571497
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd0c083fd33f7cfd3ff7ffc03043fc00c03f03ff03c1
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffcf3ffccf3330cfc33fccfc3f
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 22657571537
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff43c133f7cfd3ff3ffc00c03f00ff00c1
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f3ccff3300ccc33f0cfcf3
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 22657571557
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff7ffc03043fc00c03f03ff03c1
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f3ccff3300ccc33f0cfcf3
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 22657571597
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc080333ff7cfd0ff7ffd0f07ffc03043fc00c03f03ff0cfd
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3f3ffcff33f0ccf33f3cfc3f
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 22657579217
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccffdfff430233f7cfd00c00c10f043fd
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3f0ccf33fccfff3
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 22657595217
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33fff430200cfcfd0ff43c100c00c133f4ffd
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffffcfc3ffccfcf30fcff3f
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 23940643257
noncomputable def c1056tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x830103070c10c3330c00c000cc030001
noncomputable def c1056tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec308cc2f30bf020c0b3023c080c2
noncomputable def c1056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1056tll c1056tlr
noncomputable def c1056trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c0ccc33333bcce00cfc33
noncomputable def c1056trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3ff3cc03fc0ffc3f
noncomputable def c1056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1056trl c1056trr
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1056t⟩
theorem c1056tll_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tll.values = true := by
  decide +kernel
theorem c1056tlr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tlr.values = true := by
  decide +kernel
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1056tll c1056tlr (by decide +kernel) c1056tll_closed c1056tlr_closed
theorem c1056trl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056trl.values = true := by
  decide +kernel
theorem c1056trr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056trr.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1056trl c1056trr (by decide +kernel) c1056trl_closed c1056trr_closed
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 23940643457
noncomputable def c1057tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x70c3cf3d83d4000007003d86a17c00070c0003d83d4095dc3003cf3cf4025770c3cf3cf3d00001c3003cf60f5025770c00000f3d0002577003cf6212c0095dc3cf3d884b002577000000212c0000000000000c0095dc30000000f100095dc0003d884b095dc30000f3cf40
noncomputable def c1057tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x7210003d851a4001c8403cf6146925772100f3cf418495dc8400003d0612577210003cf418495dc84f3cf3d06100001c00f60f60c402577003cf3d8310095dc3cf3cf60c402577000003d831257721000000100400000000000c4010095dc0003cf60c4000070f3d83d831
noncomputable def c1057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 7762038137212) c1057tll c1057tlr
noncomputable def c1057trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x95dc3cf3d0321800007003d850c860095dc0003d03218000000f60f61a720095dc000004321802577003cf40c8600025700f3d869c800095cf3d82dc4e0002570003d869c800095c00002dc4e0000000000c41808000000f61a7dc2600025700f60b713800095cf3cf61a72
noncomputable def c1057trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x95cf3d83d3630000093d83d85dac000024f3d869f5f0095d33cf3d82cfc00002403d869f5f00025700f60f4d8c00002400031171b0095d30003d82cfc02574c000000b0f000000003106240c00000183d8689030002570000034c4c02574c03cf60b3f
noncomputable def c1057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 7762038033542) c1057trl c1057trr
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 501717627442281) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 6 0x3cf61a00f61a3d83d83cf3d800f3d80003d83cf60f00f60f3cf3cf00f3cf0003cf00000f0000c4000003000000), (unpackWindows 5 4 6 0x95dc00001c000257000009000000), c1057t⟩
theorem c1057tll_closed : every (GhostNGram.checkLocal c1057M c1057S 3) c1057tll.values = true := by
  decide +kernel
theorem c1057tlr_closed : every (GhostNGram.checkLocal c1057M c1057S 3) c1057tlr.values = true := by
  decide +kernel
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 3) c1057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 7762038137212) c1057tll c1057tlr (by decide +kernel) c1057tll_closed c1057tlr_closed
theorem c1057trl_closed : every (GhostNGram.checkLocal c1057M c1057S 3) c1057trl.values = true := by
  decide +kernel
theorem c1057trr_closed : every (GhostNGram.checkLocal c1057M c1057S 3) c1057trr.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 3) c1057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 7762038033542) c1057trl c1057trr (by decide +kernel) c1057trl_closed c1057trr_closed
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 3) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 501717627442281) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 23943851217
noncomputable def c1058tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32014d7000038b418e00709d8063836c276018e35b09d8ae3801b5b02b8e0dad6c000000000602b8e0000180ae38000db02b8e35ad6c0
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x30d84e1c535c0dad8714d70d6b61c400c0e138710030d85b9b535c00038714d7036c38b535c35b0e2d0030385b9b535c006d871
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330366582317) c1058tll c1058tlr
noncomputable def c1058trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1385920c09ab5b0b62000109c2d880000c86483026ad82f0f809a8070b6200010b6f09809a800bc3e026a382f0f809a8db0b62
noncomputable def c1058trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1309c2b6d357b5b05cf0012385b75c004b616dd7026ad84df0d35780705cf026a000de4c0048064a9b026a384df0d3578db05cf
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329158161807) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1b0b0e166c26384e13835b01b6001c1ad68dad00da01900018000), (unpackWindows 5 3 5 0x26b8003004d40048000), c1058t⟩
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tll.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlr.values = true := by
  decide +kernel
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330366582317) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trl.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trr.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329158161807) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 23956643237
noncomputable def c1059tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c03f0cfc333000c30300cc00f0
noncomputable def c1059tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13307cc10f07f0cf03030c3c300c1
noncomputable def c1059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c1059tll c1059tlr
noncomputable def c1059trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f338fceff3bf0e0c0830e3c38cce
noncomputable def c1059trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3f0ccf33fccfff3
noncomputable def c1059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1059trl c1059trr
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1059t⟩
theorem c1059tll_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tll.values = true := by
  decide +kernel
theorem c1059tlr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tlr.values = true := by
  decide +kernel
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c1059tll c1059tlr (by decide +kernel) c1059tll_closed c1059tlr_closed
theorem c1059trl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059trl.values = true := by
  decide +kernel
theorem c1059trr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059trr.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1059trl c1059trr (by decide +kernel) c1059trl_closed c1059trr_closed
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 23956643257
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce333bf020c08f02030bf0c030430c00c03303c330c1
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3ff3cc03f30fcf33fccfc3300ccc330ccccf3
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 23956643277
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3380c2c308ccefc300c100c030c3c30302
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f33cfcf3f0fcf3330cfc330ccff33
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 23956643337
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023c33f0c0307c0c00c000c303030c
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc33f33803330ccf33
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 23956643377
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302003bf0c0304002f03030c00c000c3030f0c
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc33f038ccef33bc33
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 23956643397
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef33830203080ce3c33f0c00c03300c300c1
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcffcf300fcc3f3ccff3330cfc330ccccf3
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 23956643457
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3023307cc1fc07c013c040c1fcf033c3cf0c3c00c003cf0f0c01
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff3cfc3f3cccc33f0cff33f33bf0e333830e303bc0e3c38033
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 23956643477
noncomputable def c1066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338cce0308cc2f30bf3c030433c00c03303cf0302
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff3cfc3f0cfcf33fccfc3300ccc330ccccf3
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1066t⟩
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tl.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 23956643497
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338302333bf3c00c033c3cf00c1
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fff3330cfc333ccccf3
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 23956643537
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30203043c13ff3cfc0ff3ffc03f0f3cfcf03f000c00f00cf0cfc
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cffcef338fce00cff33
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 23956643577
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333830203080ce3cf3f3c00c03300cf00c1
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfccf3f3cfc3f0cccf3300ccc33f0cff33
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 23956643597
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cffce00cc3ce333bcce3f383c203043023cf00300cc033cfcf00ce
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3fff3ff0fcf3f03ffff3f3ccff303cc3333ccff3333ccc3f
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 23972643257
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc23c0bf02f00b0c13008302cc07f0cc007c0c00c0c0c3c300c1
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fff3f00fccf3f3ccc3f3ccfc330ccc03333fbcfe30cff33
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 23972643277
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0c0b302c3080c100c3c0cfc33002
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 23972643337
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80c10c0bc0c00c000c3033f0c
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 23972643477
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc203fbc020c0bf023cf3f3c00c0c3cf0f00c1
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3ff0ccf33f3f803330cff33
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 23972643537
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30233f80c13ff3ffc0f04cfcf3f3c3c00c03f0fcf03fc
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc0333ffbffe30cff33
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 23975851217
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0fc33333c3cff0fefccf8f0fe030cc333efc03403023c3040030f00c000c1fc304f33e
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 23988643237
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fe30c0bc30200c0800c1c030703023cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f3c3cff0f33cccc3333ccccff3333f0cc3c33cf0cccc33030cf0c33f30cffc33
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 23988643297
noncomputable def c1078tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203043c10c08fcc00c03f00f33fcc
noncomputable def c1078tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccffefff8cfe3f0bfc203fbcfe
noncomputable def c1078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1078tll c1078tlr
noncomputable def c1078trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3ccff3ffcff33f0cc3333ccccf3
noncomputable def c1078trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ffcfff0ff3cfff3f03ffcff
noncomputable def c1078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c1078trl c1078trr
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1078t⟩
theorem c1078tll_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tll.values = true := by
  decide +kernel
theorem c1078tlr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tlr.values = true := by
  decide +kernel
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1078tll c1078tlr (by decide +kernel) c1078tll_closed c1078tlr_closed
theorem c1078trl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078trl.values = true := by
  decide +kernel
theorem c1078trr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078trr.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c1078trl c1078trr (by decide +kernel) c1078trl_closed c1078trr_closed
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 23988643337
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc08cfeff303cc3f300c13c33c0c0c3000c00c03303033f0c
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc0333ffbffe30cff33
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 23988643377
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3e0c080c10f0433e3f33ccc0f300cc00c00f03333fcc
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cfffef3f8ffe00cff33
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 23988643397
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333ffbffe33f80c203fbcfe0f07fcc03043cc00c03f03f30302
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 23988643477
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffcf3f0fcf3330cfc33fccfcfe0c08cfefff00300ff0ffc0304033
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 23988643497
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffefffbcfe0c08cfe0ffbffc03043fc00c03f03ff03c1
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffcf3ffccf3330cfc33fccfc3f
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 23988643537
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe3ff83c10c08cfe3ff3ffc00c03f00ff00c1
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f3ccff3300ccc33f0cfcf3
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 23988643577
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbffef3f83c233f83fe0f07ffc03043fc00c03f03ff0302
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3fcfff3fcfff3333cc33330cfc333ccfcf3
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 23988643597
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cfffe00cc3fe33fbcfe3ff830203043c13ff00300fc03fcfff03c2
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3ffcffcff3fcfcf30fcff330cccf3333cfff3
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
