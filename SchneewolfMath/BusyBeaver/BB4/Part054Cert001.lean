import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part054
noncomputable def c207M : Machine 4 := unpackMachine4 1095437487
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd033340cf1333c400cd000c4c03100000003c300f0c0f1
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf303300ccc33330cc3b330e0c00b3002cc0383033
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1098637487
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203c400d033403c0000c003c00031
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc330cccc0ecc08f02c308f0e
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1092301487
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33333bccec3f7ff103f4c02cfc70310fc703c000003c00c4ff1
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1095517487
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fccfce3008cce30cc3fd03f70fd0fc400000f0031c0f73fd
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1098717487
noncomputable def c211tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbe90006c78017c0a29fb3d2f028a7ecf6fc0a29fb3d2f00ca7ec00000000400000000a794017c0329fb3dbf00ca7ec
noncomputable def c211tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x176f62540005da92810001d8a4a077e90014c78dfa4001b1e0be90014c7897a400531e00000002281
noncomputable def c211tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2605166128248) c211tllll c211tlllr
noncomputable def c211tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3d2f00d8dc9f4bc0a5daf7dbf02976bd017c0363727dbf00d76bd0000005daf405f00d76bdf4bc035daf405f02976bd
noncomputable def c211tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf4bdd8f7727dbf5dbddc9017dd8f772405f5dbddc9017c0a63727d2f0298dc9f6fc0a63727d2f5dbddc9
noncomputable def c211tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4243160141257) c211tllrl c211tllrr
noncomputable def c211tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 123984021) c211tlll c211tllr
noncomputable def c211tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3d2f0000a1af6fdd8f63b7d2f0000302000a000142805f763d8ed017d76f63b7d2f5dbd8edf6fd76f63b7d2f763d8ed
noncomputable def c211tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17c035e4dbd2f0017936f6fc005e4d8002c7b1f26000a6bb7c98002d2edf26000adec7c9805f0017936
noncomputable def c211tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 674160422) c211tlrll c211tlrlr
noncomputable def c211tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3d2f763d946f4bd76f651bdbf5dbd946017dd8f651bdbf0297936f6fc035e4d805f0297936f4bc0a5e4d805f5dbd946
noncomputable def c211tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2fa40053d7a5e90006f5edfa4001bd7b7e90000f5ef4bc0002948be90000f5e97a40003d78be90006f5e
noncomputable def c211tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4243283237190) c211tlrrl c211tlrrr
noncomputable def c211tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4204505430326) c211tlrl c211tlrr
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4243283238345) c211tll c211tlr
noncomputable def c211trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25e902edf7697b6005158b7ed80145622fa40bb7ddb7ed8006562dfa40053d78bed800656297b60019588bed8014562
noncomputable def c211trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x97b66bb7ddb7e91aedf762fb66bb7dd8be91aedf762fb60bb7dda5ed82edf76dfb60bb7dda5e91aedf76
noncomputable def c211trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3842119753590) c211trlll c211trllr
noncomputable def c211trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37e937b1f76dfb74bb7dd8be937b1f7697a4dec7dd8bedd2edf762fa54bb7dda5e952edf76dfa54bb7dda5edd2edf76
noncomputable def c211trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdfb71ec7dd8bedc7b1f7697b71ec7dda5e947b1f7697b6dec7ddb7edb7b1f762fa51ec7ddb7e947b1f76
noncomputable def c211trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 819726065526) c211trlrl c211trlrr
noncomputable def c211trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3843352878966) c211trll c211trlr
noncomputable def c211trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37e78014babdf9e001aeacbe78014bab979e0052eacbe78006bab0000dec520c00047b1483001e0002eae5e78006bab
noncomputable def c211trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2fa54bb7bef7ed9aedefb000b4bb7becbed9aedefb2fa46bb7bee5e91aedefbdfa46bb7bee5ed9aedefb
noncomputable def c211trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 699326203) c211trrll c211trrlr
noncomputable def c211trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbedb7b1efb2fa4dec7bee5e937b1efbdfa4dec7bef7edd2edefbdfa54bb7becbedd2edefb97b74bb7bec002b7b1efb
noncomputable def c211trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdfb71ec7becbedc7b1efb97b71ec7bee5e947b1efbdfb6dec7bec002c7b1efb2fa51ec7bef7e947b1efb
noncomputable def c211trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2606432460539) c211trrrl c211trrrr
noncomputable def c211trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2605253058299) c211trrl c211trrr
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3069059) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2605166186334) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x763dbb7a0a5c06b801700291ec5bd8d2ed35da0bb40030000), (unpackWindows 11 3 5 0x1edfbd2f00bedfb72f6cbedefd297a45f480028000), c211t⟩
theorem c211tllll_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tllll.values = true := by
  decide +kernel
theorem c211tlllr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlllr.values = true := by
  decide +kernel
theorem c211tlll_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2605166128248) c211tllll c211tlllr (by decide +kernel) c211tllll_closed c211tlllr_closed
theorem c211tllrl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tllrl.values = true := by
  decide +kernel
theorem c211tllrr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tllrr.values = true := by
  decide +kernel
theorem c211tllr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4243160141257) c211tllrl c211tllrr (by decide +kernel) c211tllrl_closed c211tllrr_closed
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 123984021) c211tlll c211tllr (by decide +kernel) c211tlll_closed c211tllr_closed
theorem c211tlrll_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlrll.values = true := by
  decide +kernel
theorem c211tlrlr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlrlr.values = true := by
  decide +kernel
theorem c211tlrl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 674160422) c211tlrll c211tlrlr (by decide +kernel) c211tlrll_closed c211tlrlr_closed
theorem c211tlrrl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlrrl.values = true := by
  decide +kernel
theorem c211tlrrr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlrrr.values = true := by
  decide +kernel
theorem c211tlrr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4243283237190) c211tlrrl c211tlrrr (by decide +kernel) c211tlrrl_closed c211tlrrr_closed
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4204505430326) c211tlrl c211tlrr (by decide +kernel) c211tlrl_closed c211tlrr_closed
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4243283238345) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trlll_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trlll.values = true := by
  decide +kernel
theorem c211trllr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trllr.values = true := by
  decide +kernel
theorem c211trll_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3842119753590) c211trlll c211trllr (by decide +kernel) c211trlll_closed c211trllr_closed
theorem c211trlrl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trlrl.values = true := by
  decide +kernel
theorem c211trlrr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trlrr.values = true := by
  decide +kernel
theorem c211trlr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 819726065526) c211trlrl c211trlrr (by decide +kernel) c211trlrl_closed c211trlrr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3843352878966) c211trll c211trlr (by decide +kernel) c211trll_closed c211trlr_closed
theorem c211trrll_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trrll.values = true := by
  decide +kernel
theorem c211trrlr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trrlr.values = true := by
  decide +kernel
theorem c211trrl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 699326203) c211trrll c211trrlr (by decide +kernel) c211trrll_closed c211trrlr_closed
theorem c211trrrl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trrrl.values = true := by
  decide +kernel
theorem c211trrrr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trrrr.values = true := by
  decide +kernel
theorem c211trrr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2606432460539) c211trrrl c211trrrr (by decide +kernel) c211trrrl_closed c211trrrr_closed
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2605253058299) c211trrl c211trrr (by decide +kernel) c211trrl_closed c211trrr_closed
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3069059) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2605166186334) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 1159397487
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0830d3008031000030000f000d
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3303ccc330f080ce00cc333
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 22925765487
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc23008cc23fc7cf10fc7ff103c7f3c00c433c000003c3cf0cf1
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0fff3ccc3333cc03fff383ce3f38ccef0380cef33b033
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 16576997487
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc023334c0df037ccdc0c7c3c00c703c000003c30f0c31
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff03f03fccf330cfc33f3cf0ff
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 22980165487
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ff333bff1300bccecfc70310fc703c000003c00c4ff1
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 3844197547
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e003cc020334002f00803130c403c000300030f00f1
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 7684197547
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303800f0334c02f00803130c403c000300030f00f1
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 10244197547
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e003cc020334002f00803130c403c000300030f00f1
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 20484197547
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c43310cf0f3c00c70c000f330000030000300c3c
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33ff308c0e3c38f02fc08c0203c40cdf008cc2
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 23044197547
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc4c3c3cf0031cc030c000030000c0003c
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cffcc23038f0e3c0bf020334c02f0080c2
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 68237547
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c43310cf0f3c00c70c000f330000030000300c3c
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0c0ccc2f308c0ef008f0203c40cd300bf02
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 132237547
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383030334c02f00803130c403c000300030f00f1
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 196237547
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc4c3c3cf0031cc030c000030000c0003c
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc23038f0e3c0bf020334c02f0080c2
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 388237547
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4f3c00c4c31c30003c0003000cc00c3c
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f308c0e3c38f020334c02f00bf02
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 452237547
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4f3c00c4c31c30003c0003000cc00c3c
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f308c0e3c38f020334c02f00bf02
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 516237547
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4f3c00c4c31c30003c0003000cc00c3c
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc23038f0ef008f020334002300bf02
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 580237547
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4f3c00c4c31c30003c0003000cc00c3c
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc0e3c380033c0bf020334c02f00bcc2
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 708237547
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc4f3c00f0c3c00c4f00c300c000003000cc00cc0
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc333f308c0e3c3bc023c080cd003430d300bf02
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 836237547
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc433c3cf0031c30003c0003000cc00c3c
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcc23038f0e3c0bf020334c02f008cc2
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1028237547
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c43310cf0f3c00c70c000f330000030000300c3c
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0ccccc2f308c0ef008f0203c40cd300bf02
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1092237547
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4f3c00c4c31c30003c0003000cc00c3c
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f308c0e3c38f020334c02f00bf02
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 1156237547
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc4c3c3cf0031cc030c000030000c0003c
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcc23038f0e3c0bf020334c02f0080c2
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1220237547
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc40f13cf003130c73c000f33000003000c300c3c
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccc0e3c38333fc0bcc2300bc023c0bfc2
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 132317547
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c303f4c02f00803130c403c000300030f00f1
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 196317547
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0f0fc0203f4c02303803130c403c000300030f00f1
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 388317547
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c403c30f0f3ccc030c000030000c033c0
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0f0fcc2ff08c0ef008f0203c40fd300bf02
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 452317547
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3313cc40310cf0f3c30c73c000f33000003000c300c3c
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c383c33f0bfc2303bf02330bc0203f4c023c0bcc2
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 516317547
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc4c3c3cf0031c3033c00003000cc0003c
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0f0fcc2ff08c0e0c08f0203f4c02f00bf02
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 580317547
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc40f13cf003130c73c000f33000003000c300c3c
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030f0cc0e3c38003fc0bcc2300bc023c0bfc2
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 708317547
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f008c0e0ff40f103f4c0200c4cfc3ff003c000300030f0c31
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 1028317547
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc4f3c30f033c00c43c0cf033000003000c30003c
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0fcffc2f308fc23038f02fc08c0203c40fdf008cc2
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 1156317547
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f3130f0f3c00c70c0cf003000003000cc0003c
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0fcc3c2ff08c0e3c0bf0203f4c02f00bcc2
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 1220317547
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383f303f4c02f00803130c403c000300030f00f1
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 7365547
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0e33c7cf1300b03103c703c000003c00c70f1
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 74597547
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f10000c0000f000d
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 138597547
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f10000c0000f000d
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 202597547
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c002c008c0200c40f10000c0000f000d
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 266597547
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f10000c0000f000d
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 394597547
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f10000c0000f000d
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 458597547
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f10000c0000f000d
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 522597547
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c002c008c0200c40f10000c0000f000d
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 586597547
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f10000c0000f000d
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 714597547
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0023008c0e00c40f10000c0000f000d
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 842597547
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0023008c0e00c40f10000c0000f000d
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 906597547
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c703103c70f100f303c0000c00f000031
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfc0e00cf033c008c02c034c0df034c0e
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 1034597547
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340310cc40f1030003c0000c003c0033c
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333038f0e00cf0c2300b3023c08cc2
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 1098597547
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0023008c0e00c40f10000c0000f000d
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 1162597547
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300200c40f10034f000000c000c0003c
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf0e00cf0c2cc08f020308c0e
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 1226597547
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33008c0e00cc0f1003403c0000c0000c7002
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 74637547
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f10000c0000f000d
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 138637547
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f10000c0000f000d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 202637547
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c002c008c0200c40f10000c0000f000d
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 266637547
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f10000c0000f000d
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 394637547
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f10000c0000f000d
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 458637547
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f10000c0000f000d
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 522637547
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c002c008c0200c40f10000c0000f000d
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 586637547
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f10000c0000f000d
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 714637547
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0023008c0e00c40f10000c0000f000d
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 842637547
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0023008c0e00c40f10000c0000f000d
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 906637547
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0cc00330c008300e0c0cc00f100034003c000003000000c4c002
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 1034637547
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10cf00310cc40c00000c003c0003c
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333308c0e3c38f02c008c02cc0b0c2
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 1098637547
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0023008c0e00c40f10000c0000f000d
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 1162637547
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4f000000c000c0003c
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0e3c380c2300b3023c0b0c2
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 1226637547
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33008c0e00cc0f1003403c0000c0000c7002
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 138677547
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c703103c70f100f303c0000c00f000031
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0ef038c03f0f700200f703d30f4c02
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 202677547
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0023008c0e00c40f10000c0000f003d
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 266677547
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c703103c70f100f303c0000c00f000031
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00fc0e000f003c008c02c0f4c3df0f4c0e
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 394677547
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0023008c0e00c40f10000c0000f003d
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 458677547
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0023008c0e00c40f10000c0000f003d
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 522677547
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038c03c008c0200380f100f403c0000c0000c4002
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 714677547
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33300bc3dc008c0e00f403103c7c000000c0000f0c3d
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 906677547
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33300bc3dc008c0e00f403103c7c000000c0000f0c3d
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 1162677547
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce30cc00ec008c0230380f100f403c0000c0000c4002
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 74717547
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f0023008c0e00c40f10000c0000f003d
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 138717547
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f0023008c0e00c40f10000c0000f003d
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 202717547
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380c3c008c0200380f100f403c0000c0000c4002
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 394717547
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0e3c38f02300b302c30803d00c40f13c00000300030000f3002
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 458717547
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00c433103c403c0000c003c0033c
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0e3c3b0c2300b3023c08cc2
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 522717547
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0e3c38f020c0b302c30b00203c403d00f00003000f0000c4c02
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 586717547
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080f100f403c0000c003c00031
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0cc0ecc08f02c308f0e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 714717547
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc0e03cf00203f43fd30080f13ff003130f0000300003c33f003d
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 842717547
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0023008c0e00c40f10000c0000f003d
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 1034717547
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40310cc40f10f0003c0000c003c0033c
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfc23038f0ec308cc2300b3023c0b3c2
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 1162717547
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300200c40f100f4f000000c000c0003c
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0e3c383c2cc08f02c30b3c2
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 1226717547
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcf0023008c0e00c40f10000c0000f003d
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 77765547
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00cc0233c7cf1303b03103c703c000003c00c70f1
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 141765547
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00cc0233c7cf1303b03103c703c000003c00c70f1
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 205813547
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f3c3cfc0003cc0f0300cc00c000003000f000f00
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c400d03c70f133c703130c7f3cccf0f3c00c7c31
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02300bc020c08ccdf3340cd3037c0dc334002
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3c00c303cc0cf0efc3bc0e0038c0e0c38003
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 205821547
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc70313cf033cccf3f3c30f003cc0f03000003000cc03c3c
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df03400d33c7cf1c037f3103c7331f0c43313cc70f1
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc080c20c08c02f008f02f3370cd3337f0dcc34f0d0334002
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30c303000f003cc0c30e3c38c0ef30800ef03bf0e
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 205829547
noncomputable def c300tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031c0f0c3cf0f0300cc00c000003000f00003c
noncomputable def c300tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc33700d3037c0d33c7cf1f0c40f1c3c400d
noncomputable def c300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c300tll c300tlr
noncomputable def c300trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e3c0bf02030bc020c0b002f334002300b302
noncomputable def c300trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30f0030c0f3033c3bf0ef03830ecc38003
noncomputable def c300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c300trl c300trr
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c300t⟩
theorem c300tll_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tll.values = true := by
  decide +kernel
theorem c300tlr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tlr.values = true := by
  decide +kernel
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c300tll c300tlr (by decide +kernel) c300tll_closed c300tlr_closed
theorem c300trl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300trl.values = true := by
  decide +kernel
theorem c300trr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300trr.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c300trl c300trr (by decide +kernel) c300trl_closed c300trr_closed
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 205837547
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc000800f1003340c31000c430310f0c40c3c000f0303c00c00000030000cc0030c003c3c
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3033300c03030f03b00c20c038c0033cc0b03020cc083c023c00b0c023f00800c2
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 205909547
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfd0f0c400f10c0c43c3c000c40c310c0f0cf00000f0cc0000000c00003c000c3c
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf033000ccc030c03803c2c0f083c0e0fc08fc02c3c0b0c020c008f0020f008ff02
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 397797547
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc02303800300c40f10000c0000f000d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 397813547
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030034c0230380310000c0000f00f1
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 397821547
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030034c0230380310000c0000f00f1
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 397829547
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0023008c0e00c40f10000c0000f000d
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 397837547
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc02303800300c40f10000c0000f000d
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 397877547
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc02303b00300c40f10000c0000f003d
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 397893547
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10cf00310cc40c00000c003c0003c
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0cc0e3008f023308f0e
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 397901547
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f4c0230380310000c0000f00f1
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 397909547
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0cc0e3c080c23c3803d00c40f13c00000300030000f0c02
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 397917547
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f303030cf0e3c08c0ec00c03d00c40f13c00000300030000f0c02
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 461813547
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334c313cc40f130f0f3c000030000f0031
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c33c3b003cc0fcc2f008f02fc08c0e
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 461821547
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10334c310cc4f310cf0f3c000003c30f0031
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cf0ec00f303330bcc2f008f02fc08c0e
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 461829547
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008f3103c40cd3cf0031000003c30f0c31
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c33c3b003cc0fcc20c08f02fc08c0e
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 461837547
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008f3103c40cd3cf0031000003c30f0c31
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c00c303cc0cc0e3c0bf02f308f0e
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 461893547
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd3008f3130c433103c433c3cf003c00003c030f0031
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f3c33c3b003cc0cfc2ff08cc23c0bf02f308c0e
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 461909547
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd3008c313cc40f130f0f3c000030000f0031
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3cf0cf0ec00f3030f0bfc23c0bf02f308c0e
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 461917547
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f0080f10cc4f3103f4f3c00c4c3c000003c0cf0c31
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f3c3c00f303c30ffc2303bcc2fc08cc23f08f0e
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 525765547
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30033008c0e00c400000f00f1
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 1869765547
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f1000003c00c4c02
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 3149765547
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f1000003c00c4c02
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 4429765547
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc0303c4002000003c00c4c02
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 8269765547
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f1000003c00c4c02
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 9549765547
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f1000003c00c4c02
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 10829765547
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc0303c4002000003c00c4c02
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 17229765547
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0f1000003c00c4c02
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 21069765547
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf020cc40f1300833c00000c000f0031
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03c30cc033038f0ec00f303
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 22349765547
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0f1000003c00c4c02
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 23629765547
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf03c30cc033c3b003cc0c0c23008f0200c40000c0003c03c4c0e
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 717813547
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc0f0f00fc00cc0f00030000030003003300
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c703130c7c313cf3f3cf0f033cccf0031
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf33730d03370cd3037c0df3c400dc03430d
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cf333303bc0ef008f02fc08f0e
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 717821547
noncomputable def c332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3cf0f033cccf003cc0f0f000000c003300c3c
noncomputable def c332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7f3103c70f10cc7331c0c4c31f0c4f31
noncomputable def c332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c332tll c332tlr
noncomputable def c332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c0203370cd333730d3c37c0dc034c0d0c37f0d
noncomputable def c332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccf0efc3b033f308c0e3c0bf02330bc0e
noncomputable def c332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c332trl c332trr
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c332t⟩
theorem c332tll_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tll.values = true := by
  decide +kernel
theorem c332tlr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tlr.values = true := by
  decide +kernel
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c332tll c332tlr (by decide +kernel) c332tll_closed c332tlr_closed
theorem c332trl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trl.values = true := by
  decide +kernel
theorem c332trr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trr.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c332trl c332trr (by decide +kernel) c332trl_closed c332trr_closed
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 717829547
noncomputable def c333tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0031c0f0c3cf0f0f003300c000003000f00003c
noncomputable def c333tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3730dc034c0df034cf1f3c40f130c7c31c3c400d
noncomputable def c333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c333tll c333tlr
noncomputable def c333trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0800e0c0b3023c0b002300bccdc334ccd000bc02
noncomputable def c333trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3c0cc333ccccf0efc3830e303bc0ecc38033
noncomputable def c333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c333trl c333trr
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c333t⟩
theorem c333tll_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tll.values = true := by
  decide +kernel
theorem c333tlr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tlr.values = true := by
  decide +kernel
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c333tll c333tlr (by decide +kernel) c333tll_closed c333tlr_closed
theorem c333trl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333trl.values = true := by
  decide +kernel
theorem c333trr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333trr.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c333trl c333trr (by decide +kernel) c333trl_closed c333trr_closed
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 717893547
noncomputable def c334tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0ff00003ccc0f00cc00000330000c30033c0
noncomputable def c334tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4003100cc733fccfcf330fccf3f33ffc
noncomputable def c334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c334tll c334tlr
noncomputable def c334trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c230ff4cffd0c008c0fd300f4033d03cf4ccfd
noncomputable def c334trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fccccf330fccc0330c038330e0fc38c0f3
noncomputable def c334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c334trl c334trr
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c334t⟩
theorem c334tll_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tll.values = true := by
  decide +kernel
theorem c334tlr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlr.values = true := by
  decide +kernel
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c334tll c334tlr (by decide +kernel) c334tll_closed c334tlr_closed
theorem c334trl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trl.values = true := by
  decide +kernel
theorem c334trr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trr.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c334trl c334trr (by decide +kernel) c334trl_closed c334trr_closed
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 717901547
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef03b03df3c403d300b0f1c0c40f1c0f0000300003c00c4cf1
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 717909547
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf1300f40031ccff33ffc003c4033c03cf0003c000033000cc0f330fc
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f333fccc0330cc383f0e303cc33c20ff08300230ff4cffd0c308300e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 781813547
noncomputable def c337tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c30f0f00fc0003cf00030000030003003300
noncomputable def c337tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4c31f0c4f31fcf00310cf333c3cf3031
noncomputable def c337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c337tll c337tlr
noncomputable def c337trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30080cdc334ccd3037c0df3c400dc034f0d
noncomputable def c337trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cf333303bc0e3c0bf02f308f0e
noncomputable def c337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c337trl c337trr
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c337t⟩
theorem c337tll_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tll.values = true := by
  decide +kernel
theorem c337tlr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tlr.values = true := by
  decide +kernel
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c337tll c337tlr (by decide +kernel) c337tll_closed c337tlr_closed
theorem c337trl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337trl.values = true := by
  decide +kernel
theorem c337trr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337trr.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c337trl c337trr (by decide +kernel) c337trl_closed c337trr_closed
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 781821547
noncomputable def c338tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c733c3cf3f3c30f3c3c000003cc0f033c
noncomputable def c338tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0370f133c7cf13cc7f31f0c4331ccc40f1
noncomputable def c338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c338tll c338tlr
noncomputable def c338trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b0cd3337ccd3c37f0df03430dcc340cd
noncomputable def c338trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cf333303bc0efc08cc2f308f0e
noncomputable def c338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c338trl c338trr
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338tll_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tll.values = true := by
  decide +kernel
theorem c338tlr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tlr.values = true := by
  decide +kernel
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c338tll c338tlr (by decide +kernel) c338tll_closed c338tlr_closed
theorem c338trl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338trl.values = true := by
  decide +kernel
theorem c338trr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338trr.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c338trl c338trr (by decide +kernel) c338trl_closed c338trr_closed
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 781829547
noncomputable def c339tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f0f0f3cfcf003cc0f0c000003000f000c3c
noncomputable def c339tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340cdc034c0df034cf1f3c40f1f0c4f31c3c400d
noncomputable def c339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c339tll c339tlr
noncomputable def c339trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30800ecc08f02fc08c02f0080023337ccdc008302
noncomputable def c339trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3c0cc333ccccf0efc3830e303bc0ecc38033
noncomputable def c339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c339trl c339trr
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c339t⟩
theorem c339tll_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tll.values = true := by
  decide +kernel
theorem c339tlr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tlr.values = true := by
  decide +kernel
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c339tll c339tlr (by decide +kernel) c339tll_closed c339tlr_closed
theorem c339trl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trl.values = true := by
  decide +kernel
theorem c339trr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trr.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c339trl c339trr (by decide +kernel) c339trl_closed c339trr_closed
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 781837547
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x334c0cd0c3c4f0f1fc3c40031cc0c4303c00000003ccc0f000f1
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff33300ccc3333ccccff00e300cc300e0c008f0023c03bc033
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 845765547
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0ccc0233c7cf1303b03103c703c000003c00c70f1
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 1037773547
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c433c00c43310f00fc000000c0330003c
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f33f08c0e3008f023308f0e
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 1037781547
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330c34c0230380310000cc000f00f1
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 1037789547
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c40f10c34fc00000300330003c
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e03083c2303b033
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 1037797547
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d30080310cc40f13f0003c0000cc00f0033c
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33c3b0333308fc2303b333
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 1037813547
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38f02303b0330c3403103c4fc00000cc000f0c02
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 1037821547
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38f02303b0330c3403103c4fc00000cc000f0c02
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 1037829547
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3ccf0e3c08c0ec0cc00203c430d00f00003300fc000c4c02
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 1037837547
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc340310cc40f13f0003c00000c0330033c
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f33038f0e3c08cc23f08033
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 1037853547
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330cf4c0230380310000cc000f00f1
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 1037861547
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033303bc0efcf433d3cf4c0233c403103c7cc00000cc000f3cf1
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 1037869547
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c40f10cf403c0000cc03f0033c
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e3308fc2303b033
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 1037893547
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc40f13f0003c00000c0330033c
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3ccc0e3c08cc23f08f0e
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 1037901547
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38f02303b0330cf403103c4fc00000cc000f0c02
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 1037909547
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403103c4fc00000300330003c
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e3c080c2303b033
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 1037917547
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc40f13f0003c0000cc00f0033c
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf33303cf0f33038f0e3c08cc23f0b033
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 1165765547
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38fc2303b0333c080f1300833c000003c00c4cc2
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 2509765547
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1f3c70f133c43f1c0c70fc00c703c000003c03f00f1
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cff3cf00fcf3fccec0cfc0e3008c0e3338cf3
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 5069765547
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cf033b03333cc0023008031000003c03c4c0e
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 8909765547
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f33fcf0f3c0cf33333ccc0e3008f0200c40000c0003c03c4f0e
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 10189765547
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc203c4c023c08031000003c0cf0331
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cf3f33fcf3333038f0ec0cf0f3
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 11469765547
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f33fcf0f3c0cf33333ccc0e0c08f0203c400000f00313008f0e
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 17869765547
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02303b0f133c7cf100c7031000003cc0f00f1
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff33cfcf3333bccec0cf03f
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 21709765547
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33080f13008f020cf003100003c000f0331
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33cf3f33fcf3333038f0ec0cf0f3
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 24269765547
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08c023c08031000030000f00f1
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcf0f33c3b033cccccf3
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 151477547
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4031000003cc0f3031
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0e300cc02c0f4c3df0f4c0e
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 215477547
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0023008c0e00c40f10000c0000f003d
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 15389829547
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd30c4f3103c4f3c000003c30f0031
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e3c3bf02f0083023c0bcc2
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 15389909547
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4c313cc40f130f0f3c000030000f0031
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff08c0e3c3bcc2f008f02fc083c2
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 18077765547
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4031000003cc0f3031
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30ffc03303bc0e300c03f
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 100197547
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc3ef0fbc0df3c4c0d300b0f1c0c40f1c0f0000f00003c00c4cf1
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 164197547
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc3ef0fbc0df3c4c0d300b0f1c0c40f1c0f0000f00003c00c4cf1
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 420197547
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0033034c0230f803103c7c000000c0000f000d
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 548197547
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033034c0230f80310003c0000f00f1
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 868197547
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc3ef0fbc0df3c4c0d300b0f1c0c40f1c0f0000f00003c00c4cf1
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 1060197547
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4c0d00c403c0cf03313f03cc00f03f000003c003303fc0
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcc0f3c0cf333c3ccfc230f8f023c34c023308f3e
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 1188197547
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303433c00c40f1f303fc00003c00fc0003c
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f33f08c3e3008f023308f3e
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 1316237547
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3034c0230f80310003c0000f00f1
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 2596237547
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3034c0230f80310003c0000f00f1
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 3876237547
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0023008c3e00c40f10003c0000f0c0d
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 7716237547
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3034c0230f80310003c0000f00f1
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 8996237547
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3034c0230f80310003c0000f00f1
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 10276237547
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0023008c3e00c40f10003c0000f0c0d
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 16676237547
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c0230f80310003c0000f00f1
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 20516237547
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33100f033c00c40c00003c00fc03cc0
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e3cf8f023034f0d3008cc2
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 21796237547
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c0230f80310003c0000f00f1
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 23076237547
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3e3cf8f023c34c0203080f100f0031fc00000f000300f300c0d
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part054
