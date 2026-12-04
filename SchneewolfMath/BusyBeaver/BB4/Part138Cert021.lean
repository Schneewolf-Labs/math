import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c1955M : Machine 4 := unpackMachine4 709507277
noncomputable def c1955tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33000cf0300ccc3c03f000c3c3003c33f0
noncomputable def c1955tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3f07fc133343c1ff300c1c3073c1
noncomputable def c1955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1955tll c1955tlr
noncomputable def c1955trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3b00e0c3b30e3ccbf32c0c8332ccc800e
noncomputable def c1955trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3ce033b0ce0f38c33
noncomputable def c1955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1955trl c1955trr
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1955t⟩
theorem c1955tll_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tll.values = true := by
  decide +kernel
theorem c1955tlr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tlr.values = true := by
  decide +kernel
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1955tll c1955tlr (by decide +kernel) c1955tll_closed c1955tlr_closed
theorem c1955trl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955trl.values = true := by
  decide +kernel
theorem c1955trr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955trr.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1955trl c1955trr (by decide +kernel) c1955trl_closed c1955trr_closed
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 712707277
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323337ccdc0c80c100c3c30f0330c1
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc38c3333cf30e3ccbf320c38f0e
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 719107277
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8ccdf337032f0300c100c3c3030330c1
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf33c3bf0efcc830ecc38c33
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 725507277
noncomputable def c1958tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dedb49aa0077b6d250c01de3b49aa15588ed26a801de0001431558800050c0000000060147480001800000db486000778ed250c
noncomputable def c1958tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22aada4db458a8e000ec94003da4db3d7aab6936d140005a4320155623b494d1558b6d25340000000c805ea38003b25
noncomputable def c1958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466923034280) c1958tll c1958tlr
noncomputable def c1958trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xac5526dab28ef50076acaac5401dab28ef549b6aca3bd401da47ab15007691eac540000e08000006438200012190e0800049b691e
noncomputable def c1958trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22aada4d8db7aaa000e36e2aa80038db7aab693636c0038003793ac5526da559ea380004838a8e000120c003da43793
noncomputable def c1958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027916654934) c1958trl c1958trr
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027839361922) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x936c01d9b690ed2b49b690c0018000), (unpackWindows 10 3 5 0x22aabd55556203beb151dea8a8ef51c0038000), c1958t⟩
theorem c1958tll_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tll.values = true := by
  decide +kernel
theorem c1958tlr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tlr.values = true := by
  decide +kernel
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466923034280) c1958tll c1958tlr (by decide +kernel) c1958tll_closed c1958tlr_closed
theorem c1958trl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trl.values = true := by
  decide +kernel
theorem c1958trr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trr.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027916654934) c1958trl c1958trr (by decide +kernel) c1958trl_closed c1958trr_closed
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027839361922) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 728707277
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe3c5f0f4003df17c3d7a8e000f0940005f142010001466a4740778f1462901e38a32fa0077b2f8bd001df8be2f40077800050c00000000601474800018001de01e2f400000003201
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3df14793000f466a32c0038003793000f8a334f9ea38000483000e3c51e4cef50078a1e0000cbe287800062843823bd40000e0800000643820000cd48e0800062f8a1e
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025080389) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa3358be197c0078be2e3c5e8cbdf141e298a300018000), (unpackWindows 5 3 5 0xef3bd4f51c0038000), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025080389) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 731907277
noncomputable def c1960tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ef895638007bc6318e001ef58c638007bcab18e07b6e000e38007b80718e000000000601474800018001de000143007b8e318e0
noncomputable def c1960tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xef50000382000f58c7174003cab1c5d000f89571740038e31c5d0000000c805ea38003c253bda01c7174003c631c5d
noncomputable def c1960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33226304232) c1960tll c1960tlr
noncomputable def c1960trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x778f126aa000158e24780004ab891e0001896a478ef5007891e00011c48e08000571238200012d48e08000463891e
noncomputable def c1960trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e25abcb000f18e2f2c003d638bcb000f2ae2f2cef68078bcb000f1c4b4f9ea38000483000e000de4c0038e38bcb
noncomputable def c1960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32092948790) c1960trl c1960trr
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1896a55c56388c7038e003c62558e252ac6b18c6311c6201c40018000), (unpackWindows 6 3 5 0x779ded3bd4f51c0038000), c1960t⟩
theorem c1960tll_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tll.values = true := by
  decide +kernel
theorem c1960tlr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tlr.values = true := by
  decide +kernel
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33226304232) c1960tll c1960tlr (by decide +kernel) c1960tll_closed c1960tlr_closed
theorem c1960trl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960trl.values = true := by
  decide +kernel
theorem c1960trr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960trr.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32092948790) c1960trl c1960trr (by decide +kernel) c1960trl_closed c1960trr_closed
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 741507277
noncomputable def c1961tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c1961tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf3370c13f33fcc03040cd
noncomputable def c1961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1961tll c1961tlr
noncomputable def c1961trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e3ccbf32c0f83323f37fcdc0cb332
noncomputable def c1961trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c1961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1961trl c1961trr
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1961t⟩
theorem c1961tll_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tll.values = true := by
  decide +kernel
theorem c1961tlr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tlr.values = true := by
  decide +kernel
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1961tll c1961tlr (by decide +kernel) c1961tll_closed c1961tlr_closed
theorem c1961trl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961trl.values = true := by
  decide +kernel
theorem c1961trr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961trr.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1961trl c1961trr (by decide +kernel) c1961trl_closed c1961trr_closed
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 744707277
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbcc13337ccd03070c100c3c30f030cc1
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3e30cccf30cfb33eccc8f32fcc8f3e
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 751107277
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323337ccdc0c80c100c3c30f0330c1
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cf33e3ccbf320cf8f3e
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 757507277
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ea38003a25000f48b68f4000000320101de3a4daa0077b6936a80001488c8040778e9150c01deda45430000369118000000000601474800018001de00014300778e916a8
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe000de4c003d2237933bd516d2718ef54db49c67a8e000120c00045b489e000136d227800044643823bd40000e0800000643823bd401d2278ef500749c6
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025956413) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9b6916d003a36931d26da44748d26da45b488c0018000), (unpackWindows 5 3 5 0xef3bd4f51c0038000), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025956413) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 3266315277
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323337ccdc0c80c100c3c30f0330c1
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3ccf33ccbf3230cfcf3
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 4546315277
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccbccdc0c833203070c100c3c30f030ccd
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f33cfcf303cb0f230ccc0f
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 5826315277
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8ccdf337032f0300c100c3c3030330c1
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fc3cccf3fcc8c3303cfcf3
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 8386315277
noncomputable def c1968tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1deda49aa0077b69250c01de3a49aa15788e926a801de0001431578800050c0000000060147480001800000da486000778e9250c
noncomputable def c1968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22abd24da458a8e000e894003d24da3d7aaf4936914000524320155e23a494d1578b6925340000000c805ea38003a25
noncomputable def c1968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1475512706728) c1968tll c1968tlr
noncomputable def c1968trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe000de4ef1549b4bca7a8e000120e2a380004833bd401d2f2af150074bcabc540000e08000006438200012190e08ef549b4bca
noncomputable def c1968trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f1549b495f7aaf493634e2abd24d8d33bd526d257deab80038d33bd401d247ef15007491f000126d247e2ab80038d3
noncomputable def c1968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025783699) c1968trl c1968trr
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027839361922) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x936801d1b490e92a49b490c0018000), (unpackWindows 10 3 5 0x22abbd5755e203bef151dea8a8ef51c0038000), c1968t⟩
theorem c1968tll_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tll.values = true := by
  decide +kernel
theorem c1968tlr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tlr.values = true := by
  decide +kernel
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1475512706728) c1968tll c1968tlr (by decide +kernel) c1968tll_closed c1968tlr_closed
theorem c1968trl_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968trl.values = true := by
  decide +kernel
theorem c1968trr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968trr.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025783699) c1968trl c1968trr (by decide +kernel) c1968trl_closed c1968trr_closed
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027839361922) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 12226315277
noncomputable def c1969tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x198c68940005b31a257a8e000e894004d2d98d00000000c8040004631a25001398c6340004e696cc8001318c6340077800050c0000000060147480001803bda01d3320004db318d0
noncomputable def c1969tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x778e926ab000f4cd2cfcef5007491f00016cd120c003800379300019a5a47c00052d2483000118d120c000006438201de3a668d4ef500003827a8e000120c0006634483
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86874661) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x296c8e99cd2d4cd003a5b31cc6318c40018000), (unpackWindows 5 3 5 0xef3bd4f51c0038000), c1969t⟩
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tl.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tr.values = true := by
  decide +kernel
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86874661) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 14786315277
noncomputable def c1970tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc333f03cfc330f0000c0f0300c3c033f0
noncomputable def c1970tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3430cdcc334f00ccffc0fff0fffc000c1
noncomputable def c1970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1970tll c1970tlr
noncomputable def c1970trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cfc03200ccb3fcd03f37cfcd0ff34ffcd
noncomputable def c1970trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcffcf3f0fcffc33f3fccc30f300cfc0f3f
noncomputable def c1970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1970trl c1970trr
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1970t⟩
theorem c1970tll_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tll.values = true := by
  decide +kernel
theorem c1970tlr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tlr.values = true := by
  decide +kernel
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1970tll c1970tlr (by decide +kernel) c1970tll_closed c1970tlr_closed
theorem c1970trl_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970trl.values = true := by
  decide +kernel
theorem c1970trr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970trr.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1970trl c1970trr (by decide +kernel) c1970trl_closed c1970trr_closed
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 17346315277
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32c0cbc320ccb0c13337c0c00c3c300307ccd
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33ff0cccf333cbcf230cfcf3
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 18626315277
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323337ccdc0c80c100c3c30f0330c1
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfccf33ccbf3230cfcf3
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 706331277
noncomputable def c1973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf33cc8332cccbf32f3f70c133f7c0c00c3c300307032
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1973t⟩
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  decide +kernel
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 709539277
noncomputable def c1974tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3303cc0033c0c03330f00fc3c3000c303003c33f0
noncomputable def c1974tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f73c13f07fc13307cc1f0040c1c3043c1
noncomputable def c1974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1974tll c1974tlr
noncomputable def c1974trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c3800ec038c0eccc8f3200cb0320ccbf32
noncomputable def c1974trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffccc3333cfcf3c3383ce3c3bf0e033b3ce
noncomputable def c1974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1974trl c1974trr
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1974t⟩
theorem c1974tll_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tll.values = true := by
  decide +kernel
theorem c1974tlr_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tlr.values = true := by
  decide +kernel
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1974tll c1974tlr (by decide +kernel) c1974tll_closed c1974tlr_closed
theorem c1974trl_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974trl.values = true := by
  decide +kernel
theorem c1974trr_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974trr.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1974trl c1974trr (by decide +kernel) c1974trl_closed c1974trr_closed
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 712739277
noncomputable def c1975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0cb0c1f0f4cfdc007c0100c3c30f0300c1
noncomputable def c1975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0e30cfc333ccbf32f0c8332ccc8c0e
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1975t⟩
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tl.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tr.values = true := by
  decide +kernel
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 715939277
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc307c3d33f7c0100c3c30f0300c1
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cff320ccb3323cc8c0e
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 719139277
noncomputable def c1977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c010307c3000c0c30f0330c1
noncomputable def c1977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0ec0ccc333ccbf32c0c8332ccc8c0e
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1977t⟩
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tl.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tr.values = true := by
  decide +kernel
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 725539277
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c0103070c1c030c0c00c3c300033c0c
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc0ef038c33ccc8f3200cb0320ccbf32
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 728739277
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdf0f4cfdc0f70c100f4c3df0070013007c0c00c3c3000040c1
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f03b00e3038c33fccb3323ccbc32c0c8c320cc800e
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 731939277
noncomputable def c1980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c3233f7cfd00c80c1c307c0c00c3c30f007c3d
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f038c33f0cc00ec038f320ccb332fcc8c0e
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1980t⟩
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tl.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 741539277
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc307c3d33f7c0100c3c30f0300c1
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0f8c3333cff320ccb3323cc8c3e
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 744739277
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc307c3d33f7c0100c3c30f0300c1
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0f8c3333cff320ccb3323cc8c3e
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 747939277
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc3d33f7cfdf0040c100c3c30f0330c1
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3fcc8c3e0ccb3323ccbc3e
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 751139277
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc3d33f7cfdf0040c100c3c30f0330c1
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccc3eccc8f32fccbc3e
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 757539277
noncomputable def c1985tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f730ccfc00400c1cc3c0f00c000c0f0300c3c030cc
noncomputable def c1985tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3300f8f03ecc0cfc032cc3f403fdf0ff40332
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c1985t⟩
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tl.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tr.values = true := by
  decide +kernel
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 760739277
noncomputable def c1986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f4c3df0f40fdf0040c100c3c30f0330c1
noncomputable def c1986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc3e30cccf33ccbf32c0c8332ccc8c3e
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1986t⟩
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tl.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tr.values = true := by
  decide +kernel
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 709547277
noncomputable def c1987tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3333f00033c0c03c30f000c3030f0c03f0
noncomputable def c1987tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f73c13f07fc13307cc1ff300c1c3043c1
noncomputable def c1987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1987tll c1987tlr
noncomputable def c1987trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3800ec03bc0eccc8f3200cb0320ccbf32
noncomputable def c1987trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff30f3b3cefc380cec338c33
noncomputable def c1987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1987trl c1987trr
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1987t⟩
theorem c1987tll_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tll.values = true := by
  decide +kernel
theorem c1987tlr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tlr.values = true := by
  decide +kernel
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1987tll c1987tlr (by decide +kernel) c1987tll_closed c1987tlr_closed
theorem c1987trl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987trl.values = true := by
  decide +kernel
theorem c1987trr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987trr.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1987trl c1987trr (by decide +kernel) c1987trl_closed c1987trr_closed
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 712747277
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f7032c0040c100c3c30f0330c1
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccbc0e
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 715947277
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333cff32ccc8f32f03b03233f7cfd0304030f0c3c0cc304332
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 719147277
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf0300c100c0c30f0c30c1
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03330cccf3fcc8c0e0ccb3323ccbc0e
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 725547277
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70c133f7c0c00c3c3030300c1
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333cff320ccb3323ccbc0e
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 728747277
noncomputable def c1992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc3d33f7cfd03070c100c3c30f030c3d
noncomputable def c1992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccbc0e
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1992t⟩
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tl.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tr.values = true := by
  decide +kernel
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 731947277
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbcfd00cb03203070c100c3c30f030cfd
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0e30cfc33003b00eccc8f32fcc8c0e
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 741547277
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333cff32ccc8f32f0fb03233f7cfd0304030f0c3c0cc304332
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 744747277
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c304cfdf3f7c0100c3c30f0300c1
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccc3eccc8f32fccbc3e
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 747947277
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfdc0c80c100c3c30f0330c1
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fcc8c33
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 751147277
noncomputable def c1997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40c100c3c30f0330c1
noncomputable def c1997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fcc8c33
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1997t⟩
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tl.values = true := by
  decide +kernel
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tr.values = true := by
  decide +kernel
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 757547277
noncomputable def c1998tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1bdedf40f35037b7d0000f0dedf40079ef7b53c01e60ded4f0079c37b53c9a8e006df40079ef7b7a801e60dedea0079c37b7a80000f87ec70000000018051d20000600079800050c01e6f86dea0079be1b53c
noncomputable def c1998tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ef6fecd01e7bdbe0a4003c36fecd0001bdbf2740006f6f2013cd40dbf2766a38003ea50000000c804003c36da74000fbdb69d00006f6da640000f86df60f35036da649a8e00369d0000436f201
noncomputable def c1998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1056421840) c1998tll c1998tlr
noncomputable def c1998trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1fa0dedaf807ebe1b6be00320dedaf807a6f7bdb601e90def6d800a6f7bdb69ab2006daf807a037bdb601e8f86f6d800a037bdb651e800036d800000643820001b790e0947e800068e9aa8006f6d800a437bdb6
noncomputable def c1998trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ef6f993000e000e64c003c36f993002db7c37f8f35437bdee3cd5bdef7ba6a380004833cd4f86f7b8f356df0dee3cd4006f7b807eef7b6be01fb0dedaf800cef7b6be000fb7c3f38f35037bdee
noncomputable def c1998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3426203326) c1998trl c1998trr
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045019231106) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x37bdc37b06f6f86c00dedf0dedf0dbc0018000), (unpackWindows 5 3 5 0xf33cd5351c0038000), c1998t⟩
theorem c1998tll_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tll.values = true := by
  decide +kernel
theorem c1998tlr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tlr.values = true := by
  decide +kernel
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1056421840) c1998tll c1998tlr (by decide +kernel) c1998tll_closed c1998tlr_closed
theorem c1998trl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trl.values = true := by
  decide +kernel
theorem c1998trr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trr.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3426203326) c1998trl c1998trr (by decide +kernel) c1998trl_closed c1998trr_closed
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045019231106) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 760747277
noncomputable def c1999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333cff32ccc8f32f0fb03233f7cfd0304030f0c3c0cc304332
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1999t⟩
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  decide +kernel
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 3266355277
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f7032c0040c100c3c30f0330c1
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cff320ccb3323cc8c33
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 4546355277
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3cff32ccc8f3230cf03233f7cfd0304030f0c3c0cc304332
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 5826355277
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf0300c100c0c30f0c30c1
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0ffccb0330ccb3323cc8c33
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 8386355277
noncomputable def c2003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70c133f7c0c00c3c3030300c1
noncomputable def c2003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3cff320ccb3323cc8c33
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2003t⟩
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tl.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tr.values = true := by
  decide +kernel
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 9666355277
noncomputable def c2004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40c100c3c30f0330c1
noncomputable def c2004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cff320ccb3323cc8c33
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2004t⟩
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tl.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tr.values = true := by
  decide +kernel
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 12226355277
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8332c3f4cfdf3f40c1c307c3000c0c30f0300fd
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff3cc00fc03cc33f0cc0333ccbf32c0cccf3
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 14786355277
noncomputable def c2006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3cff32ccc8f3230cf03233f7cfd0304030f0c3c0cc304332
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2006t⟩
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  decide +kernel
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 17346355277
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfdc0c80c100c3c30f0330c1
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccc33ccc8f32fccbc33
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 18626355277
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40c100c3c30f0330c1
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccc33ccc8f32fccbc33
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 22466355277
noncomputable def c2009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3cff32ccc8f3230cf03233f7cfd0304030f0c3c0cc304332
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  decide +kernel
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 709571277
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133f4fccff300c1f0303cc00c3c3000333cc
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc0cec338c33ccc8f3200cb0320ccbf32
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 712771277
noncomputable def c2011tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f33c0cf3303ccc3c03f000c3c3003c33f0
noncomputable def c2011tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7fc100f40fd0f073c100040c1c304fc1
noncomputable def c2011tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2011tll c2011tlr
noncomputable def c2011trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3bf32c03830e0ccb3320ff4032c0c8f32
noncomputable def c2011trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff30f3b3cefc380cec338c33
noncomputable def c2011tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2011trl c2011trr
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2011t⟩
theorem c2011tll_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tll.values = true := by
  decide +kernel
theorem c2011tlr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tlr.values = true := by
  decide +kernel
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2011tll c2011tlr (by decide +kernel) c2011tll_closed c2011tlr_closed
theorem c2011trl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011trl.values = true := by
  decide +kernel
theorem c2011trr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011trr.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2011trl c2011trr (by decide +kernel) c2011trl_closed c2011trr_closed
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 715971277
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7fcc03070c10f333cc00c3c30f030fcc
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc0cec338c333ccbf32c0c8332ccc800e
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 728771277
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e2ce498a4f178079dc500012672e7400000032010001cb8c8062a38003da501e23cee8f0078b39750c3c5401ee870000339718000000000601474800018001e200014322f88003cc8
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfcb8e24cf1780728b38a8e000120e2aa000396e3c6801e65b80038003893000fc9339180788e4c7aa000f9933918000006438201e23cc9944f15000038200017190e08f15499c95e
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036429764177) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1267003cb39767243cc8039724ccc99cb8c0018000), (unpackWindows 6 3 5 0x789e2f3c55151c0038000), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036429764177) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 731971277
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7fcc03070c10f333cc00c3c30f030fcc
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0ce30cccf33ccbf32c0c8332ccc80ce
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 735171277
noncomputable def c2015tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f03c3c3f0f00cfc030f0000c0f030fc0c330f0
noncomputable def c2015tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c333fff03c0333ff0fcfc00ff00ffc0fff0
noncomputable def c2015tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c2015tlll c2015tllr
noncomputable def c2015tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffccf3f303fcccff30f3ccf0f3033ccccf300fcc
noncomputable def c2015tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccff7c3fd0cff4f0fd03f0430fdcc3f403fd
noncomputable def c2015tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2015tlrl c2015tlrr
noncomputable def c2015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c2015tll c2015tlr
noncomputable def c2015trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00ef00c8033203ccb3ffd03ff7cffd0fff4fffd
noncomputable def c2015trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f38c3cef0f3803cec0338c0cef033b03ce
noncomputable def c2015trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c2015trll c2015trlr
noncomputable def c2015trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccfc3330ccccf03333f3bcfcecc0cc0333
noncomputable def c2015trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc30f30cfcf3f3303ccfcf330fcccff33
noncomputable def c2015trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c2015trrl c2015trrr
noncomputable def c2015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200654) c2015trl c2015trr
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3f00), c2015t⟩
theorem c2015tlll_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tlll.values = true := by
  decide +kernel
theorem c2015tllr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tllr.values = true := by
  decide +kernel
theorem c2015tll_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c2015tlll c2015tllr (by decide +kernel) c2015tlll_closed c2015tllr_closed
theorem c2015tlrl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tlrl.values = true := by
  decide +kernel
theorem c2015tlrr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tlrr.values = true := by
  decide +kernel
theorem c2015tlr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2015tlrl c2015tlrr (by decide +kernel) c2015tlrl_closed c2015tlrr_closed
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c2015tll c2015tlr (by decide +kernel) c2015tll_closed c2015tlr_closed
theorem c2015trll_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015trll.values = true := by
  decide +kernel
theorem c2015trlr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015trlr.values = true := by
  decide +kernel
theorem c2015trl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c2015trll c2015trlr (by decide +kernel) c2015trll_closed c2015trlr_closed
theorem c2015trrl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015trrl.values = true := by
  decide +kernel
theorem c2015trrr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015trrr.values = true := by
  decide +kernel
theorem c2015trr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c2015trrl c2015trrr (by decide +kernel) c2015trrl_closed c2015trrr_closed
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200654) c2015trl c2015trr (by decide +kernel) c2015trl_closed c2015trr_closed
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 741571277
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133f4fccff300c1f0303cc00c3c3030333cc
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0fe30cccf33ccbf32c0c8332ccc80fe
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 744771277
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c130f4c013f33fcc03070cc0f33c0c00c3c3003333cc
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cf0fec0f80fe30ccf32fcc8332f3f7032ccc803e
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 747971277
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f703203070c133f73cc3f33c0c00c3c300f33fcc
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf0fe30cfc33fcc8c3e0ccb3323cc80fe
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 757571277
noncomputable def c2019tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e376cd4d0078807753401e376ddaa0078b5d76a801e201cd4d00005db9a1c0000d76e870078800050c0000000060147480001803c5401e687007880776a8
noncomputable def c2019tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xedbb7314003baedcc58a8e000f2940788e6d729000e3bb731400000032010000d9b48040005db36d001e2d75d4d0f1500736d00000d75db400003aed201
noncomputable def c2019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32444740916) c2019tll c2019tlr
noncomputable def c2019trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c54dbb6f78f153aedbde3c54ebb6f38f150003bde3c543bb6f78f150003bce3c543bb6f380005da438200000190e080004da4382000f36bb718f1536edbce
noncomputable def c2019trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xedbb624c003baed893000e39b624c003b66d893000e3bb624c00a4daebee8a8e000120c00a36ed9e68aa8000e79800a0eed9e60028ebb67980038003893
noncomputable def c2019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036510751710) c2019trl c2019trr
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036429296514) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x35d7bb6e01deed980739b5cebb5b768eed6cda39b40018000), (unpackWindows 5 3 5 0xf13c55151c0038000), c2019t⟩
theorem c2019tll_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tll.values = true := by
  decide +kernel
theorem c2019tlr_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tlr.values = true := by
  decide +kernel
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32444740916) c2019tll c2019tlr (by decide +kernel) c2019tll_closed c2019tlr_closed
theorem c2019trl_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019trl.values = true := by
  decide +kernel
theorem c2019trr_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019trr.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036510751710) c2019trl c2019trr (by decide +kernel) c2019trl_closed c2019trr_closed
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036429296514) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 767171277
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f7032c307fcc0304cfdcf33ccc0f33c0c00c3c303330fcc
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcc0fec3fbf32ccc8f32c0f8c33
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 709579277
noncomputable def c2021tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc0f3000cf0300ccc3c03f000c3c3003c33f0
noncomputable def c2021tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fdcf04fc103070c10f07fc1
noncomputable def c2021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2021tll c2021tlr
noncomputable def c2021trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3bf32003b00e0ccb332fff4032c0c8f32
noncomputable def c2021trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff30f3b3cefc380cec338c33
noncomputable def c2021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2021trl c2021trr
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2021t⟩
theorem c2021tll_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tll.values = true := by
  decide +kernel
theorem c2021tlr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tlr.values = true := by
  decide +kernel
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2021tll c2021tlr (by decide +kernel) c2021tll_closed c2021tlr_closed
theorem c2021trl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021trl.values = true := by
  decide +kernel
theorem c2021trr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021trr.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2021trl c2021trr (by decide +kernel) c2021trl_closed c2021trr_closed
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 712779277
noncomputable def c2022tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c100040c1c307ccc00c3c30f033fcc
noncomputable def c2022tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff40fd3f07fc100f4cfd
noncomputable def c2022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2022tll c2022tlr
noncomputable def c2022trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330efccb00e0c3b33200cb0320cc8f32
noncomputable def c2022trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33fc3b0cecf38cf3
noncomputable def c2022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2022trl c2022trr
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2022t⟩
theorem c2022tll_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tll.values = true := by
  decide +kernel
theorem c2022tlr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tlr.values = true := by
  decide +kernel
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2022tll c2022tlr (by decide +kernel) c2022tll_closed c2022tlr_closed
theorem c2022trl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022trl.values = true := by
  decide +kernel
theorem c2022trr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022trr.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2022trl c2022trr (by decide +kernel) c2022trl_closed c2022trr_closed
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 725579277
noncomputable def c2023tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2db8807d96401e346f6590078d1b46c8b6e346d1b20078807d9640001977ac7007880746c800000000601474800018001e20001432db880746c8
noncomputable def c2023tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b6da37b140038e8dec505b63a37b14003b68dec5000146f72762a38003ea50000000c80400037b92013c5401f72740788fb9729
noncomputable def c2023tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3141988505956) c2023tll c2023tlr
noncomputable def c2023trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdc643a369d8f190003a76dc64000e9d8f190e8da760001dc90e08000772e382002d46f73b4f15000038200000190e08003f72ef46
noncomputable def c2023trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b6dee62ec0038fb98bb05b63ee62ec003b7b98bb000e000e24c0038fb9893dc64da369d800b772edfa8a8e000120c003b7b9893
noncomputable def c2023tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037560240758) c2023trl c2023trr
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58431321) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x146f403eb7b91f7346d003a772e6d1a3a340018000), (unpackWindows 8 3 5 0x5b6005adb880f13c55151c0038000), c2023t⟩
theorem c2023tll_closed : every (GhostNGram.checkLocal c2023M c2023S 2) c2023tll.values = true := by
  decide +kernel
theorem c2023tlr_closed : every (GhostNGram.checkLocal c2023M c2023S 2) c2023tlr.values = true := by
  decide +kernel
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 2) c2023tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3141988505956) c2023tll c2023tlr (by decide +kernel) c2023tll_closed c2023tlr_closed
theorem c2023trl_closed : every (GhostNGram.checkLocal c2023M c2023S 2) c2023trl.values = true := by
  decide +kernel
theorem c2023trr_closed : every (GhostNGram.checkLocal c2023M c2023S 2) c2023trr.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 2) c2023tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037560240758) c2023trl c2023trr (by decide +kernel) c2023trl_closed c2023trr_closed
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 2) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58431321) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 728779277
noncomputable def c2024tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x865e01ee1521978ef7bc8865f7bdef221978003bc800000000601474800018001de00014321978077bc8
noncomputable def c2024tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3bd401eea7400000032010000ce54804077d59c854865f7bee150077c99c854865f2672152197d59c854
noncomputable def c2024tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2308426414164) c2024tlll c2024tllr
noncomputable def c2024tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcbe17beeb972f80efbae53be17beeb96197b395641865f7dd5904077b3956413be03beeb96197def2641865e01c99061978ef26417c323bdf6f5ea38003da501de3dd58a5f0c8077dbd7c337bdf6f4077df75641
noncomputable def c2024tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89770653) c2024tll c2024tlr
noncomputable def c2024trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcbe17bde5bb2f8007796ecbe03bde5b9f0cf2ace3e7c33bab38f8003f2ace3ecbe0000e5b9f0cde4ce3e0001ca90e09f0c8e4ce3e3bd40000e0b2f8499cae53be15672b972f8559cae500000190e08003eeace3e
noncomputable def c2024trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7c32ce55ecdf0c8f757b37c337dd5ecdf0c8ef27b3000ece55e4df0c80727b37c337bc9ecdea380004833be1cab33cb2f872accf23be1bab33cb2f80e4ccf23be179333cb2f85e4ccf2cbe1bab33c80038003793
noncomputable def c2024tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028659662066) c2024trl c2024trr
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028721855205) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xab392672f7d8efb00f77bdc77b8077672b7dd47badef21de401cb9566eacbc9839300018000), (unpackWindows 9 3 5 0x3e19cbe077c219780ef3bd4f51c0038000), c2024t⟩
theorem c2024tlll_closed : every (GhostNGram.checkLocal c2024M c2024S 2) c2024tlll.values = true := by
  decide +kernel
theorem c2024tllr_closed : every (GhostNGram.checkLocal c2024M c2024S 2) c2024tllr.values = true := by
  decide +kernel
theorem c2024tll_closed : every (GhostNGram.checkLocal c2024M c2024S 2) c2024tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2308426414164) c2024tlll c2024tllr (by decide +kernel) c2024tlll_closed c2024tllr_closed
theorem c2024tlr_closed : every (GhostNGram.checkLocal c2024M c2024S 2) c2024tlr.values = true := by
  decide +kernel
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 2) c2024tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89770653) c2024tll c2024tlr (by decide +kernel) c2024tll_closed c2024tlr_closed
theorem c2024trl_closed : every (GhostNGram.checkLocal c2024M c2024S 2) c2024trl.values = true := by
  decide +kernel
theorem c2024trr_closed : every (GhostNGram.checkLocal c2024M c2024S 2) c2024trr.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 2) c2024tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028659662066) c2024trl c2024trr (by decide +kernel) c2024trl_closed c2024trr_closed
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 2) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028721855205) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 741579277
noncomputable def c2025tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c2025tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7fc103f70fd0f073c1ff300c1c304fc1
noncomputable def c2025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2025tll c2025tlr
noncomputable def c2025trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3323ccbf32fff70320ff73fd3ff4332
noncomputable def c2025trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3c3fb3feccf8f3efcf8c33
noncomputable def c2025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2025trl c2025trr
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2025t⟩
theorem c2025tll_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tll.values = true := by
  decide +kernel
theorem c2025tlr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tlr.values = true := by
  decide +kernel
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2025tll c2025tlr (by decide +kernel) c2025tll_closed c2025tlr_closed
theorem c2025trl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trl.values = true := by
  decide +kernel
theorem c2025trr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trr.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2025trl c2025trr (by decide +kernel) c2025trl_closed c2025trr_closed
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 744779277
noncomputable def c2026tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1f333fcc00c3c30f030c01
noncomputable def c2026tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f4c3dcf04fc1ff040fd
noncomputable def c2026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2026tll c2026tlr
noncomputable def c2026trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbf3200fb03e0ccb3323ff7ffdc0c8f32
noncomputable def c2026trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c2026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2026trl c2026trr
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2026t⟩
theorem c2026tll_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tll.values = true := by
  decide +kernel
theorem c2026tlr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tlr.values = true := by
  decide +kernel
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2026tll c2026tlr (by decide +kernel) c2026tll_closed c2026tlr_closed
theorem c2026trl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026trl.values = true := by
  decide +kernel
theorem c2026trr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026trr.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2026trl c2026trr (by decide +kernel) c2026trl_closed c2026trr_closed
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 757579277
noncomputable def c2027tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1976db6007880756c801e356d5b20078edb56c80001977ec70078e5db6a800000000601474800018001e20001430078e5db534
noncomputable def c2027tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22a38003ea53c5401f727400055bdc9d0001b6f72740003b6d20101e356f6590078edbd9640000000c80400037b9201
noncomputable def c2027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346986852) c2027tll c2027tlr
noncomputable def c2027trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf15772edee0001b690e080007724382000fdcbbf18f150000382000e3ab7b14003b6adec5000eedb7b140000064382
noncomputable def c2027trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b7b9893000e000e24c003bb6d893000e3ee624c00b772edfe3c643ab6bd8f1936adaf63c64edb6bda2a38000483
noncomputable def c2027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037503052534) c2027trl c2027trr
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32362960681) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1b6f6ade807dcbb6dee47dcedb5ab6a01d7b973b6d6d5a3ab40018000), (unpackWindows 5 3 5 0xf13c55151c0038000), c2027t⟩
theorem c2027tll_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027tll.values = true := by
  decide +kernel
theorem c2027tlr_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027tlr.values = true := by
  decide +kernel
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346986852) c2027tll c2027tlr (by decide +kernel) c2027tll_closed c2027tlr_closed
theorem c2027trl_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027trl.values = true := by
  decide +kernel
theorem c2027trr_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027trr.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037503052534) c2027trl c2027trr (by decide +kernel) c2027trl_closed c2027trr_closed
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32362960681) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
