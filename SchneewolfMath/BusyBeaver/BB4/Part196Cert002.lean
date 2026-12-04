import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c102M : Machine 4 := unpackMachine4 2328647277
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf4ddf704003df77dc1000f7dd3704000537428100017dd0a04f078017dc183e00002f8007802fbbd001e1bbeef40f05000991c00000000600078000050c01e1ba6ef400000003281
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3df748173c1e00620dc003800381701e00bee8fa0a38000483000f4dd205c0006efba1e82a400030980006e853823c140000e0800000653820001ba6e878078030d7aa
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032134428361) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bbec17dee9b00317dde9bb8017bee94dd00018000), (unpackWindows 5 3 5 0xf03c1e78280038000), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032134428361) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 2357447277
noncomputable def c103tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e0005d4d007800176a83f60005daa007837776a801e0ddd5430f05000991c00000000600000377518001e00001430000377591c
noncomputable def c103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7e82eddc10001bbb4a04078032d7a9000e0bb770400000032813f6000654d000037776c83c140065b200006ea3281
noncomputable def c103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32270415156) c103tll c103tlr
noncomputable def c103trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x95dbbbd682a40003298003e5afec23c1576eef580005da53823c140000e08000006538200015194e080005dbba9e
noncomputable def c103trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7e832d83f000fba8e05c00382ed817000fbbb605e0a380004833c1576eef7bb050000be6000f76eebd80038003817
noncomputable def c103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032134331358) c103trl c103trr
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055841729) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x176ec00cb777002eddd4196eeed05dbba8c0018000), (unpackWindows 6 3 5 0x7e9fb001e078280038000), c103t⟩
theorem c103tll_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tll.values = true := by
  decide +kernel
theorem c103tlr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tlr.values = true := by
  decide +kernel
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32270415156) c103tll c103tlr (by decide +kernel) c103tll_closed c103tlr_closed
theorem c103trl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trl.values = true := by
  decide +kernel
theorem c103trr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trr.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032134331358) c103trl c103trr (by decide +kernel) c103trl_closed c103trr_closed
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055841729) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 2360647277
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf30ccccfffcb3f23fc803e00c80f1c3c40cc00c300cc3303f2
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 2370255277
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf30ccccf3fc83f2cfcbff2c3370f1033700c00c000c03c4032
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 2370279277
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf003cccfffcb3f23fc8c3300c80cdc3340f100c300cc3c43f2
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 2370335277
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333cff20fcb3f2ffc803203f70fd03c4030c030c0cc3c7032
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 2370391277
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c3300c80fdc3f40f100c300cc3c43f2
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 2453447277
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x770ef06a854dc3bc1aa007736f050c01dc04c1aa153701306a801dc0001431537000050c0000000060153a00001800000dbc06000770ef050c
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ca9de0dbb972a6000ef44003a60dbb972a69836ee4003de0dbb954dcdbc14d0000000328154dcdbc1aa1537013053454dc3bc14d00005e03281
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32001427112) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee541b79c29b9506de70a6e500099c23b9401de70a6e500779c23b94002607a6e5000981e9b940000e08000006538200010194e0800041b781e
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72a77835d7dca98000a2772a6000dd7dca9a60d75f728e000120c00380037179b9401de138ee541b784e9b9506de138003de03717
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023544883278) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023544394626) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x106dc03bb6f01de004c2f06a60d0013780c0018000), (unpackWindows 7 3 5 0xe54d53700ee9b9477280038000), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32001427112) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023544883278) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 2) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023544394626) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 2469447277
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333c0fe3fcbff2c3f83f200cb03203c4030c030c0cc3c73f2
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 2485447277
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf59b6ae400000032810001588ca04003a62dab901dcdac543007701316a80000000060000036b118001dc000143007736b36a8
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf588dc5cee54db59c6728e000120c0038003717000116d62780004db589e00000194e0800044653823b940026278ee545b59c6
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023544394626) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136d62dab6b36d6204c6b36a62d0013588c0018000), (unpackWindows 4 3 5 0x1dc77280038000), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023544394626) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 2488647277
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc700f1303c7c0f130333c0cc000c0c00cf003000f1
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcbc3f20cfcb33f200fcb03f230fc7c3f1c00c8c3f2
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c112tll c112tlr
noncomputable def c112trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f8fff2fffcb003ef3fc83ff203fcb0ff233fcb3ff2
noncomputable def c112trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf0cf3f33cf3cf3cf0cf0c0cc30cfcc33ff0cf
noncomputable def c112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c112trl c112trr
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112trl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112trl.values = true := by
  decide +kernel
theorem c112trr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112trr.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c112trl c112trr (by decide +kernel) c112trl_closed c112trr_closed
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 2498247277
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccf30ccff2ffc80cf0fcb0f100cb00c00c000c03c73f2
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 1346247297
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff2ffc8003c3c43f200c300c03c73f2
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 1413447297
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c3c4cf1f3c70cc00c700c00c303003300f1
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000c00f303f3ce3f3bff2cfc8ff20f3bfce
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 1419847297
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf203cbcf100cb0f2c3c703103c700c00c303000c4cf1
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf300ffce000cc0fcf3b0ce0f3800e3fcbff20338fce
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 1423047297
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f233c7cf103c803103c400c00c3030c0330f1
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf303c0cfc33cfceff383ce3fcbff2cf38003
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 1439047297
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccc0300ccc3303f0cfc00f000c3030c3c000c
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8ff1ffc40f2f3c43f103c70f133c73f1
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0c0030c0f303cf38fce3fcbff20f3bfce
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3c3ff0f303c30fcc3c0cf
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 1445447297
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c3c4cf1f3c7ccc00c700c00c303033300f1
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000f00f303f3fe3ffbff2cfc8ff20ffbffe
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 1451847297
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf203cbcf1f0cb0f2c3c703103c700c00c303000c4cf1
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff00fffe000cc0fcffbcfe0ffbc3e3fcbff233f8ffe
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 1455047297
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8cf1f3c40f200c40f100c3030c0330f1
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c003303cccfcff8ffe3fcbff20ffbffe
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1461447297
noncomputable def c122tllll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1d664f8d92830a71358000000a0c50c696000000283000000193e3643000000000000000c00a7143000000030058a7d60000000c00000758000000a0c
noncomputable def c122tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x31358a64f8d985c0a7143000038da6400758a64f8d985c1629c5193e36613050c4d60038d93ca0a7135800e364f2850c6960038d93ca143135800e364a3c
noncomputable def c122tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 129192854703912) c122tllll c122tlllr
noncomputable def c122tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x1d62880000001404758a7038d93d48c95629c0e364f523259655993e364a842a595664f8d92a1139655993e364a844d629c0000035231c4e55993e364a8458a95664f8d92a10c4e55993e364a8496558a64f8d985c079562993e3661702a558a64f8d985c139562993e36617000795664f8d92a1079655993e364a84
noncomputable def c122tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2039394616581972336) c122tlll c122tllr
noncomputable def c122tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x1d629c3e36614546596558f8d98512958a7140000038cc4a96558f8d9851297139563e366144a4796558f8d9851294e59563e366144a562a558f8d98512929c4d63e366144a401e558f8d9851290001d63e366144a5a58a200000005010000000000031404000000f8d90c50150c4d63e366144a4c4e558f8d985129
noncomputable def c122tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x29c50c8d93e36539c4d628000015f2231a58a0000057c8801d628000015f220000008d90c51c08000002364f8d91e31358a0000057c89c50c6838d93e3597143130e364f8d65629c4c38d93e35969629f0000038d66558a70f8d9851511d629f0000038d65358a7c00000e3590000070e364f8d64000000000314702
noncomputable def c122tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1394047769913086289) c122tlrl c122tlrr
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1394042205554869505) c122tll c122tlr
noncomputable def c122trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x58a9658d98519568a7139636614655a0079658d9851956a558a9636614655a1d62a58d98519569358a9636614655a50c4e58d98519569629c4e36614655a0000078d98519569c50c4e36614655a4d629c0000e34d49358a72364f8d94e95629c8d93e36538758a7000038d35295629c0000e34d4800079636614655a
noncomputable def c122trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x71358a0000e365f801d62800038d97e31358a0000e365f939562a3661465721e558a8d985195c8a9562a36614657296558a8d985195c8c4d62a36614657229c50c8d93e34da801d62a3661465724e59658d98519569c4e59636614655a1e59658d98519568a9659636614655a9659658d98519569c4d62a366146572
noncomputable def c122trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 886744460087813466) c122trll c122trlr
noncomputable def c122trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x29c4e53e3661591e558a94f8d98564750c4e53e3661591c758a94f8d98564758a7140038d930fc000794f8d9856474d62a53e3661591c00001c00000d6174d629f000000585da58a7c00000161758a714000000303c01d62800000080371358a000000200cc696280000008031d629f000000585c00001cf8d90d617
noncomputable def c122trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x7143130e364f5a3d629c4c00000d68f71431a0000035a3d39562a364f8dc671e558a8d93e3719ca9562a364f8dc6796558a8d93e3719cc4d62800038dc674e59653e3661591e596594f8d9856471e59653e3661591d62a594f8d9856473139653e3661591dc4e594f8d9856472a59653e3661591c01d62a364f8dc67
noncomputable def c122trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8542447514179143) c122trrl c122trrr
noncomputable def c122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 894354302908815742) c122trl c122trr
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 529356726675757390) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x8d93e30000e33e366164f8d90038d90e364f3e3643000003000000), (unpackWindows 47 4 6 0x9659654e59652a59651e596571396531396558a96500796529c4e550c4e59562a54d62a51d62a50001e569629f4d629f1d629f95629c4d629c1d629c71431a9659564e59562a59561e595671395631395658a95600795650c69629c4d650c4d60001d658a71458a71371431329c50c96558a4e558a2a558a1e558a31a58a71358a31358a00758a000007000000), c122t⟩
theorem c122tllll_closed : every (GhostNGram.checkLocal c122M c122S 3) c122tllll.values = true := by
  decide +kernel
theorem c122tlllr_closed : every (GhostNGram.checkLocal c122M c122S 3) c122tlllr.values = true := by
  decide +kernel
theorem c122tlll_closed : every (GhostNGram.checkLocal c122M c122S 3) c122tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 129192854703912) c122tllll c122tlllr (by decide +kernel) c122tllll_closed c122tlllr_closed
theorem c122tllr_closed : every (GhostNGram.checkLocal c122M c122S 3) c122tllr.values = true := by
  decide +kernel
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 3) c122tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2039394616581972336) c122tlll c122tllr (by decide +kernel) c122tlll_closed c122tllr_closed
theorem c122tlrl_closed : every (GhostNGram.checkLocal c122M c122S 3) c122tlrl.values = true := by
  decide +kernel
theorem c122tlrr_closed : every (GhostNGram.checkLocal c122M c122S 3) c122tlrr.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 3) c122tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1394047769913086289) c122tlrl c122tlrr (by decide +kernel) c122tlrl_closed c122tlrr_closed
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 3) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1394042205554869505) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122trll_closed : every (GhostNGram.checkLocal c122M c122S 3) c122trll.values = true := by
  decide +kernel
theorem c122trlr_closed : every (GhostNGram.checkLocal c122M c122S 3) c122trlr.values = true := by
  decide +kernel
theorem c122trl_closed : every (GhostNGram.checkLocal c122M c122S 3) c122trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 886744460087813466) c122trll c122trlr (by decide +kernel) c122trll_closed c122trlr_closed
theorem c122trrl_closed : every (GhostNGram.checkLocal c122M c122S 3) c122trrl.values = true := by
  decide +kernel
theorem c122trrr_closed : every (GhostNGram.checkLocal c122M c122S 3) c122trrr.values = true := by
  decide +kernel
theorem c122trr_closed : every (GhostNGram.checkLocal c122M c122S 3) c122trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8542447514179143) c122trrl c122trrr (by decide +kernel) c122trrl_closed c122trrr_closed
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 3) c122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 894354302908815742) c122trl c122trr (by decide +kernel) c122trl_closed c122trr_closed
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 3) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 529356726675757390) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 1464647297
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72aa000eee400000653820000000ca040770ef16a9749c3bc5aa4f970077944965c01de510077000050c000000006015570000180749c0001431ca40000281
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x74b23bc5cdf2e9000375f72aa0001c5c003800371701f23bc5cde4e500778d63b94000100f2e95e2dcba93940016a88003de2dcba3b9401de35a4e50000403
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023544416930) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bc40018000), (unpackWindows 12 3 5 0x74b203e5caae5d2965c7cb9d2700ee939477280038000), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023544416930) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 1467847297
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc80f2c3c8cf103c70f1f3c73ccc3303ccc030030c0c000c0330031
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333cc0f033fccf000cffefff83fe3fcbff2cff800f
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1474247297
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000cff2ffc8c030fc8032c0c80f100c300cc3c73f2
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1538247297
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff2ffc8003c3c43f200c300c03c73f2
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1669447297
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f133c7cf103330cc00c3030c0300f1
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c003003cccfcf38fce3fcbff20f3bfce
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 1675847297
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f3c40320fc80f1c3c400c00c3030c030cf1
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ffce000cc030f3b3ce00380cec338fce
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 1679047297
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2c0300f100c303000330f1
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf3f3bfceffc83cecf38003
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1685447297
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33f03c30c33c03ce0f3c403f2c000c30f133c3000f133cc00030300c00f30300300cf1
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1688647297
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33f00030fc3c03ce033c803f203f3830f103cc400f133fc00030300c0c3f0300303ff1
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 1691847297
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4cf0c003c430f133cc0c00c000c0c03003cc00f0c
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccfc0f0c33c30c33f000303cc803f200f3803c3
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 1695047297
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf03c0f0f03c000c03f200f3b0c03003c4c00c330300c30000c0c030330c030f1
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 1701447297
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f133c7cf13333ccc00c3030c0300f1
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c003c03cccfcff8ffe3fcbff20ffbffe
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 1711047297
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f233c7cf10fc80f100c3030c0330f1
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c003333cffeffc83fecffbffe
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 1717447297
noncomputable def c136tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x69358000029d1a4d600020f281d628f8597da2358a3e165f6800758f8592831a50c00001d200000000000c0000003e164300007580000283001d600020f28
noncomputable def c136tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x70083e1591e35a165f44a638d68597d12929a50001d84c400008590c5018e358f85929f1629a0083d484000000003140401d68597d129
noncomputable def c136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132861559982716) c136tll c136tlr
noncomputable def c136trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1d6280000200c01e365f4635a1e38d97d18d6a38e365f4635a58a6883e16539629a01d853520000000c51c080000643147020000083e16478000765f4635a
noncomputable def c136trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa693000756878e38e165f591c758a20f85a678d62883e1699c01e38597d6470001c0003585c00078590d61729a50000830fc78e38597d647
noncomputable def c136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 340341798471683) c136trl c136trr
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183150299046233) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x83e18597c001d3e164020f0002216430000c0000), (unpackWindows 14 3 6 0x8e38c78e30078d629a8e35878d66935801d629a50a6938d628758a0001c0000), c136t⟩
theorem c136tll_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tll.values = true := by
  decide +kernel
theorem c136tlr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tlr.values = true := by
  decide +kernel
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132861559982716) c136tll c136tlr (by decide +kernel) c136tll_closed c136tlr_closed
theorem c136trl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136trl.values = true := by
  decide +kernel
theorem c136trr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136trr.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 340341798471683) c136trl c136trr (by decide +kernel) c136trl_closed c136trr_closed
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183150299046233) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
