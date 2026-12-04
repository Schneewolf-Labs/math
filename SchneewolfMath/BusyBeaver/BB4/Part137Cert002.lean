import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c72M : Machine 4 := unpackMachine4 15365355337
noncomputable def c72tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf0033c0ccf0303c0ff30003c3c0f03ccc0fc30f0cc0f030000c3c030f30c3cf30
noncomputable def c72tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f3000c1f3333cf0cf0333c3ccf3033cff0f00300ff030fc3c3f033fc3c30c
noncomputable def c72tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c72tll c72tlr
noncomputable def c72trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf203cc830f20f334ffc10c334033203f0433c13cf04fcc13c3043cc100f043fc1
noncomputable def c72trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff38033f3f338ff0e3c338f3ce03c38330e3cc38fc0e0ffc8f00e00c383f0e
noncomputable def c72tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c72trl c72trr
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c72t⟩
theorem c72tll_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tll.values = true := by
  decide +kernel
theorem c72tlr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tlr.values = true := by
  decide +kernel
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c72tll c72tlr (by decide +kernel) c72tll_closed c72tlr_closed
theorem c72trl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trl.values = true := by
  decide +kernel
theorem c72trr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trr.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c72trl c72trr (by decide +kernel) c72trl_closed c72trr_closed
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 16645355337
noncomputable def c73tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf0f33c0c0f0f3cc0ff30f03c0fc30f0cc0f030000c3c030f30c0f330
noncomputable def c73tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c73tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c73tll c73tlr
noncomputable def c73trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3343ccd03cc80fc10ff0433c13c304fcc13cf04ffc1
noncomputable def c73trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00cfcfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c73tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c73trl c73trr
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c73t⟩
theorem c73tll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tll.values = true := by
  decide +kernel
theorem c73tlr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlr.values = true := by
  decide +kernel
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c73tll c73tlr (by decide +kernel) c73tll_closed c73tlr_closed
theorem c73trl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trl.values = true := by
  decide +kernel
theorem c73trr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trr.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c73trl c73trr (by decide +kernel) c73trl_closed c73trr_closed
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 20485355337
noncomputable def c74tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c3ccf0f03c0ff30303c00cf03ccc0fc30f0cc0f030000c3c030f30c3cf30
noncomputable def c74tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c74tll c74tlr
noncomputable def c74trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c83cf200cc830cd0f3340f320ff04f3c103f0403c13c304fcc10cf04ffc1
noncomputable def c74trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00cfcfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c74t⟩
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tll.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlr.values = true := by
  decide +kernel
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trl.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trr.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 21765355337
noncomputable def c75tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33c003f0f03c0ff30303c0ccf03ccc0fc30f0cc0f030000c3c030f30c3cf30
noncomputable def c75tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfcc00307ccccf3c33c0ccf0f33c00cf3030cff0f0fc00ff0f3fc3c30c
noncomputable def c75tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c75tll c75tlr
noncomputable def c75trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3343ccd03cc80fc10ff0433c103304fcc13cf04ffc1
noncomputable def c75trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00cfcfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c75tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c75trl c75trr
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c75t⟩
theorem c75tll_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tll.values = true := by
  decide +kernel
theorem c75tlr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tlr.values = true := by
  decide +kernel
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c75tll c75tlr (by decide +kernel) c75tll_closed c75tlr_closed
theorem c75trl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75trl.values = true := by
  decide +kernel
theorem c75trr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75trr.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c75trl c75trr (by decide +kernel) c75trl_closed c75trr_closed
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 23045355337
noncomputable def c76tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33c003f0f03c0ff30303c0ccf03ccc0fc30f0cc0f030000c3c030f30c3cf30
noncomputable def c76tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfcc00307ccccf3c33c0ccf0f33c00cf3030cff0f0fc00ff0f3fc3c30c
noncomputable def c76tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c76tll c76tlr
noncomputable def c76trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf20f3c80f320f33403320c3c83fc13ff04f3c13f30433c103f0430cd
noncomputable def c76trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00cfcfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c76tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c76trl c76trr
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c76t⟩
theorem c76tll_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tll.values = true := by
  decide +kernel
theorem c76tlr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tlr.values = true := by
  decide +kernel
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c76tll c76tlr (by decide +kernel) c76tll_closed c76tlr_closed
theorem c76trl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76trl.values = true := by
  decide +kernel
theorem c76trr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76trr.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c76trl c76trr (by decide +kernel) c76trl_closed c76trr_closed
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 2565395337
noncomputable def c77tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc3f3003c30f0f0c333000c303030c0f30
noncomputable def c77tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc1c007301cc330cccf300c1
noncomputable def c77tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c77tll c77tlr
noncomputable def c77trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c83323ccbf32f3f4c32ff040fd33f7c32
noncomputable def c77trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ffce303fc0f3c3bf0effcbc0e0c3bcce
noncomputable def c77tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c77trl c77trr
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c77t⟩
theorem c77tll_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tll.values = true := by
  decide +kernel
theorem c77tlr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tlr.values = true := by
  decide +kernel
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c77tll c77tlr (by decide +kernel) c77tll_closed c77tlr_closed
theorem c77trl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77trl.values = true := by
  decide +kernel
theorem c77trr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77trr.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c77trl c77trr (by decide +kernel) c77trl_closed c77trr_closed
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 15365395337
noncomputable def c78tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3f3003c30f0f0c333000c303030c0f30
noncomputable def c78tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1fc040c133073ccc03330cc333c01
noncomputable def c78tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c78tll c78tlr
noncomputable def c78trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0cc8cf23fc8cfd3f07fc103f7cfd
noncomputable def c78trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cffcce0c38f0efc3bfce
noncomputable def c78tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c78trl c78trr
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c78t⟩
theorem c78tll_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tll.values = true := by
  decide +kernel
theorem c78tlr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tlr.values = true := by
  decide +kernel
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c78tll c78tlr (by decide +kernel) c78tll_closed c78tlr_closed
theorem c78trl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78trl.values = true := by
  decide +kernel
theorem c78trr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78trr.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c78trl c78trr (by decide +kernel) c78trl_closed c78trr_closed
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 1285435337
noncomputable def c79tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c3ccf0303c3cf303fcc3c0f0f0cc0fc3000cc0f030000c3c030f30c0f330
noncomputable def c79tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3333c3ccf0333cf0c003300cccf3033cff0f00300ff030fc3c3f033fc3c30c
noncomputable def c79tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c79tll c79tlr
noncomputable def c79trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc830f20f3f4ffc10c3f4033203f0433c13cf040cc100304f0c13f3043fc1
noncomputable def c79trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3803cf3f338ff0e3c338f3ce03c38330e3cc38f00e0cfc83ff23f0383f0e
noncomputable def c79tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c79trl c79trr
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249804) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c79t⟩
theorem c79tll_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tll.values = true := by
  decide +kernel
theorem c79tlr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tlr.values = true := by
  decide +kernel
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c79tll c79tlr (by decide +kernel) c79tll_closed c79tlr_closed
theorem c79trl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79trl.values = true := by
  decide +kernel
theorem c79trr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79trr.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c79trl c79trr (by decide +kernel) c79trl_closed c79trr_closed
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249804) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 3845435337
noncomputable def c80tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0333c3ccf0303c3cf303fcc3c0f0f0cc3cc303f0c0f030000c3c030030c0f330
noncomputable def c80tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3ccf0333cccc03c30030cf0c33cf0c03030000cf0030cff0f0fc00ff0f3fc3cc0c
noncomputable def c80tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c80tll c80tlr
noncomputable def c80trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f20c3c83cf200cc830fd0f3f40f320ff04f3c103f04fcc100304f0c10cf04ffc1
noncomputable def c80trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3803cf3f338f0ce03338f3ce3fc380f0e0fc38330e3c038fc0e3cc3800ce
noncomputable def c80tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c80trl c80trr
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249804) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c80t⟩
theorem c80tll_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tll.values = true := by
  decide +kernel
theorem c80tlr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tlr.values = true := by
  decide +kernel
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c80tll c80tlr (by decide +kernel) c80tll_closed c80tlr_closed
theorem c80trl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80trl.values = true := by
  decide +kernel
theorem c80trr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80trr.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c80trl c80trr (by decide +kernel) c80trl_closed c80trr_closed
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249804) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 7685435337
noncomputable def c81tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c3ccf0303c3cf303fcc3c0f03ccc0fc30f0cc0f030000c3c030f30c00f30
noncomputable def c81tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c81tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c81tll c81tlr
noncomputable def c81trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c83cf200cc830fd0f3f40f320ff04f3c103f04fcc13c3040cc10cf04ffc1
noncomputable def c81trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00f3cfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c81tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c81trl c81trr
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c81t⟩
theorem c81tll_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tll.values = true := by
  decide +kernel
theorem c81tlr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tlr.values = true := by
  decide +kernel
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c81tll c81tlr (by decide +kernel) c81tll_closed c81tlr_closed
theorem c81trl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trl.values = true := by
  decide +kernel
theorem c81trr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trr.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c81trl c81trr (by decide +kernel) c81trl_closed c81trr_closed
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 10245435337
noncomputable def c82tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf0f33c0c0f0f3cc0ff30f03c0fc30f0cc0f030000c3c030f30c0f330
noncomputable def c82tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c82tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c82tll c82tlr
noncomputable def c82trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3f43cfd03cc80fc10ff0433c13c304fcc13cf04ffc1
noncomputable def c82trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00f3cfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c82tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c82trl c82trr
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c82t⟩
theorem c82tll_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tll.values = true := by
  decide +kernel
theorem c82tlr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tlr.values = true := by
  decide +kernel
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c82tll c82tlr (by decide +kernel) c82tll_closed c82tlr_closed
theorem c82trl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82trl.values = true := by
  decide +kernel
theorem c82trr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82trr.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c82trl c82trr (by decide +kernel) c82trl_closed c82trr_closed
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 14085435337
noncomputable def c83tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c3ccf0303c3cf303fcc3c0f0f0cc3cc303f0c0f030000c3c030030c0f330
noncomputable def c83tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33303cccf0333c30cf3c3030ccf3033cff0f00300ff030fc3c3f033fc0030c
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c83tll c83tlr
noncomputable def c83trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc830f20f3f4ffc10c3f4033203f0433c13cf04f0c1f3f3000c13f3043fc1
noncomputable def c83trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3803ff3f338ff0e3c338f3ce03c38330e3cc38f00e0cfc83ff23f0383f0e
noncomputable def c83tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c83trl c83trr
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c83t⟩
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tll.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlr.values = true := by
  decide +kernel
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83trl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trl.values = true := by
  decide +kernel
theorem c83trr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trr.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c83trl c83trr (by decide +kernel) c83trl_closed c83trr_closed
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 15365435337
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf0f33c0c0f0f3cc0ff30f03c0fc30f0cc0f030000c3c030f30c0f330
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3f43cfd03cc80fc10ff0433c13c304fcc13cf04ffc1
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00ffcfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 20485435337
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf0f33c0c0f0f3cc0ff30f03c0fc30f0cc0f030000c3c030f30c0f330
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c85tll c85tlr
noncomputable def c85trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3f43cfd03cc80fc10ff0433c13c304fcc13cf04ffc1
noncomputable def c85trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00ffcfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trl.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trr.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 21765435337
noncomputable def c86tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf0f33c0c0f0f3cc0ff30f03c0fc30f0cc0f030000c3c030f30c0f330
noncomputable def c86tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3333cff0f00300ff030fc3c3f033fc3cc0c
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c86tll c86tlr
noncomputable def c86trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c803320c3f43cfd03cc80fc10ff0433c13c304fcc13cf04ffc1
noncomputable def c86trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00ffcfcce3fc38f0ce3cf38f30e03c38fc0e0ffc8f00e0cc383f0e
noncomputable def c86tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c86trl c86trr
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c86t⟩
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tll.values = true := by
  decide +kernel
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tlr.values = true := by
  decide +kernel
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86trl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86trl.values = true := by
  decide +kernel
theorem c86trr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86trr.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c86trl c86trr (by decide +kernel) c86trl_closed c86trr_closed
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 2821283397
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26738000382dcce0000e080000e31b5101e6000eca40038071b5139ce0000e0800a00718d8c3980000804f35000344400000000600f35000018001e8000e3600000003201
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf3c000372301e601a30ac0038e319da01e601c55180038076a4e9e1c000183c0038003992000038da878079800050e00000190e080004636382c3b6000264a7870004db2
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2042659603330) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x30ed9e7876e603ce7876e6799ce739c0038000), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2042659603330) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 7941283397
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3333cccfc300ccc300f0c3c033000c3030ccc03f0
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf20ccb3323ccb3c13f07cc1c304cc10f07fc1
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc03f33bfce000f30e3c3bc0e3fcbff20c3bf0e
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cfcf0c00f0c3c0c3c30cf030c0f303fc0c3c3
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 15621283397
noncomputable def c89tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x3201000f300003b29dcf14000718d800014000718d83cf14000718d89e1cd00000201000f4000038d801e6a000034449ee6a00003444c6e6a00000180000000000018001e6a000001809e1dc000008909e374000038d8
noncomputable def c89tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x7000039920000000e36a1e000001c636382dcf0e00011b710000000064382000f30000050e01e7800e31b519ee7800e31b51dcf1b00071b510000700071b513cf1b00071b510000000e31b513cf0e00011b71
noncomputable def c89tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2783357851155241) c89tll c89tlr
noncomputable def c89trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xdcf1b000119da0000700e319dadcf1b00076a4e0000700076a4e3cf1b00076a4e3cf1b000119da000f3000715463cf73000715469ee7800236dbadcf0e00004e3601e7800236dba9e37300000546dcf7300071546
noncomputable def c89trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x3cf7300068c2bdcf7300068c2b9ee7800003723dcf0e0000068f01e7800003723000f300068c2b01e7800e36a6e9ee7800e36a6e3cf731c636de29ee7b00e319da000f31c636de2dcf731c636de23cf0e0000068f
noncomputable def c89tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33513644693978) c89trl c89trr
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1072083966643766) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0xe3100071000110000300000), (unpackWindows 14 4 5 0xdcf1b3cf1b9ee7b01e7b9ee7801e789e373dcf733cf73000f3dcf0e3cf0e0000700000), c89t⟩
theorem c89tll_closed : every (GhostNGram.checkLocal c89M c89S 3) c89tll.values = true := by
  decide +kernel
theorem c89tlr_closed : every (GhostNGram.checkLocal c89M c89S 3) c89tlr.values = true := by
  decide +kernel
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 3) c89tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2783357851155241) c89tll c89tlr (by decide +kernel) c89tll_closed c89tlr_closed
theorem c89trl_closed : every (GhostNGram.checkLocal c89M c89S 3) c89trl.values = true := by
  decide +kernel
theorem c89trr_closed : every (GhostNGram.checkLocal c89M c89S 3) c89trr.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 3) c89tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33513644693978) c89trl c89trr (by decide +kernel) c89trl_closed c89trr_closed
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 3) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1072083966643766) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 20741283397
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30700cc3333ccc3c03f000c303003c33f0
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32cf04fc13307cc10f07fc1
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff38f0efc3bccef03830ef3c8ff2ffcb30e
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c300fc0ff3c0ff03c00cc03f00f0c3
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 1669283397
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c03f0cfc333000c30300cc00f0
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10304cc1f3070cc3033c0ccc333cc
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c91tll c91tlr
noncomputable def c91trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c91trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cf03000cc03f00ff03
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trl.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trr.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 2949283397
noncomputable def c92tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03330c003300c30330f00fc333000c303003c33f0
noncomputable def c92tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff04cc1f3043c10c07301cf30001c0040c1
noncomputable def c92tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c92tll c92tlr
noncomputable def c92trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c3bcf23fcbff23ccbf3230cbc320cc8cf2
noncomputable def c92trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cf03fc0c00f000cc03fc3bcceff3bc03
noncomputable def c92tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c92trl c92trr
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c92t⟩
theorem c92tll_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tll.values = true := by
  decide +kernel
theorem c92tlr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tlr.values = true := by
  decide +kernel
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c92tll c92tlr (by decide +kernel) c92tll_closed c92tlr_closed
theorem c92trl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trl.values = true := by
  decide +kernel
theorem c92trr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trr.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c92trl c92trr (by decide +kernel) c92trl_closed c92trr_closed
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 4229283397
noncomputable def c93tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0c0f0f03c3c330000c3c030f30c3cf30
noncomputable def c93tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc30ff033fc3c3f000fc303f030fc00ff0
noncomputable def c93tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c93tllll c93tlllr
noncomputable def c93tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x307c3ccf3f33c0ccf0c33cf0cf3330fc0c0f0333c0cfc030300ccc030f00cf3033fc0c
noncomputable def c93tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245772) c93tlll c93tllr
noncomputable def c93tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0733c13cf07fcc13c307f0c13f30433c1
noncomputable def c93tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8ffc1fff043fc1c3f04cfc1f3f073fc1
noncomputable def c93tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c93tlrll c93tlrlr
noncomputable def c93tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ccbfc3200ccb3c32f30c83c323f0cb0c32fc0c80c32cc0c8c032f00c830323c0c8cc32
noncomputable def c93tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c93tlrl c93tlrr
noncomputable def c93tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c93tll c93tlr
noncomputable def c93trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc80f32c3cc8f332f0cc83332ccccbf332
noncomputable def c93trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cb30f23c3cbff320fccb3f323fcc830f2
noncomputable def c93trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249650) c93trlll c93trllr
noncomputable def c93trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc38fc0eff038f00e3ffcbfff2fc0383ff23cfcbf3f20cfcb3cf23f3cbfcf2ccfcb3ff2
noncomputable def c93trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c93trll c93trlr
noncomputable def c93trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc3bcf0e0fc3b0f0e3cc3bf30e03c38cf0e
noncomputable def c93trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff38f3cefcf38fcceffc38f0cefc33bfcce
noncomputable def c93trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c93trrll c93trrlr
noncomputable def c93trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03f300f3c03fc00fc003cc00f0c03fff03fcc0cff03ff00cf003fc00cfc033cc0c000f
noncomputable def c93trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c93trrl c93trrr
noncomputable def c93tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c93trl c93trr
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c93t⟩
theorem c93tllll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tllll.values = true := by
  decide +kernel
theorem c93tlllr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlllr.values = true := by
  decide +kernel
theorem c93tlll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c93tllll c93tlllr (by decide +kernel) c93tllll_closed c93tlllr_closed
theorem c93tllr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tllr.values = true := by
  decide +kernel
theorem c93tll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245772) c93tlll c93tllr (by decide +kernel) c93tlll_closed c93tllr_closed
theorem c93tlrll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrll.values = true := by
  decide +kernel
theorem c93tlrlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrlr.values = true := by
  decide +kernel
theorem c93tlrl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c93tlrll c93tlrlr (by decide +kernel) c93tlrll_closed c93tlrlr_closed
theorem c93tlrr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrr.values = true := by
  decide +kernel
theorem c93tlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c93tlrl c93tlrr (by decide +kernel) c93tlrl_closed c93tlrr_closed
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c93tll c93tlr (by decide +kernel) c93tll_closed c93tlr_closed
theorem c93trlll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trlll.values = true := by
  decide +kernel
theorem c93trllr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trllr.values = true := by
  decide +kernel
theorem c93trll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249650) c93trlll c93trllr (by decide +kernel) c93trlll_closed c93trllr_closed
theorem c93trlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trlr.values = true := by
  decide +kernel
theorem c93trl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c93trll c93trlr (by decide +kernel) c93trll_closed c93trlr_closed
theorem c93trrll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrll.values = true := by
  decide +kernel
theorem c93trrlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrlr.values = true := by
  decide +kernel
theorem c93trrl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c93trrll c93trrlr (by decide +kernel) c93trrll_closed c93trrlr_closed
theorem c93trrr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrr.values = true := by
  decide +kernel
theorem c93trr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c93trrl c93trrr (by decide +kernel) c93trrl_closed c93trrr_closed
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c93trl c93trr (by decide +kernel) c93trl_closed c93trr_closed
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 5509283397
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff030fc3ccf000fc3c3f0f03c3cf30303c3cc30000c3c030f0cc0ccf0
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c13f307cfccf3333c3cc00307c30cf3c33cc0cf0030300c0f033c0cc
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c94tll c94tlr
noncomputable def c94trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc38f30e3c03833f20ffc8fc0e0c3c8033203cc83fc13cf040fc13ff043cf2
noncomputable def c94trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff030003cfc033c00c0c033cc0cf3ce3ff38f0ce0fc38ff0e3f3380003
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trl.values = true := by
  decide +kernel
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trr.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 8069283397
noncomputable def c95tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c0fc33f000300f000c3030ccc30f0
noncomputable def c95tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073ccf03330cc3300c1
noncomputable def c95tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c95tll c95tlr
noncomputable def c95trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c95trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cf03000cc03f00ff03
noncomputable def c95tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c95trl c95trr
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c95t⟩
theorem c95tll_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tll.values = true := by
  decide +kernel
theorem c95tlr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tlr.values = true := by
  decide +kernel
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c95tll c95tlr (by decide +kernel) c95tll_closed c95tlr_closed
theorem c95trl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95trl.values = true := by
  decide +kernel
theorem c95trr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95trr.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c95trl c95trr (by decide +kernel) c95trl_closed c95trr_closed
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 10629283397
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c30303f0cfc000cccc00f000c30300cc30f0
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c83c13f07fc10304cc1cc330cccf33cc1
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c3bff20038c0e33cbcf20cc8f32fcc8ff2
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cf03fc0c00f000cc03fc3bcceff3bc03
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 11909283397
noncomputable def c97tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c0fc33f000300f000c3030ccc30f0
noncomputable def c97tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073ccf03330cc3300c1
noncomputable def c97tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c97tll c97tlr
noncomputable def c97trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c97trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cf03000cc03f00ff03
noncomputable def c97tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c97trl c97trr
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c97t⟩
theorem c97tll_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tll.values = true := by
  decide +kernel
theorem c97tlr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tlr.values = true := by
  decide +kernel
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c97tll c97tlr (by decide +kernel) c97tll_closed c97tlr_closed
theorem c97trl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97trl.values = true := by
  decide +kernel
theorem c97trr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97trr.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c97trl c97trr (by decide +kernel) c97trl_closed c97trr_closed
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 15749283397
noncomputable def c98tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c30303f0cfc000cccc00f000c30300cc30f0
noncomputable def c98tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307f010304cc13007c01cc330cccf30f01
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c98tll c98tlr
noncomputable def c98trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38c0ef03830e33c8ff23f07fc10cc800e
noncomputable def c98trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fff0300fcc3f300fc03f33bfce000cf03
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c98t⟩
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tll.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tlr.values = true := by
  decide +kernel
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98trl.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98trr.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 17029283397
noncomputable def c99tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f0003300c03c30f000c3030ccc03f0
noncomputable def c99tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83c13f07fc10304cc1cc330cccf33cc1
noncomputable def c99tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c99tll c99tlr
noncomputable def c99trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bff2f03830e33cbcf20cc8f32fcc8ff2
noncomputable def c99trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fff0300fcc3f300fc03f33bfce000cf03
noncomputable def c99tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c99trl c99trr
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c99t⟩
theorem c99tll_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tll.values = true := by
  decide +kernel
theorem c99tlr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tlr.values = true := by
  decide +kernel
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c99tll c99tlr (by decide +kernel) c99tll_closed c99tlr_closed
theorem c99trl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99trl.values = true := by
  decide +kernel
theorem c99trr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99trr.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c99trl c99trr (by decide +kernel) c99trl_closed c99trr_closed
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 18309283397
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c0fc33f000300f000c3030ccc30f0
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073ccf03330cc3300c1
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c100tll c100tlr
noncomputable def c100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcf03000cc03f00ff03
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trl.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trr.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 20869283397
noncomputable def c101tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0333f0003300c03c30f000c3030ccc03f0
noncomputable def c101tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc1f3043c1f3333cc03330cc33300c1
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c101tll c101tlr
noncomputable def c101trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c101trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffc0c03ff00c3033c0cc3f
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c101t⟩
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tll.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tlr.values = true := by
  decide +kernel
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101trl.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101trr.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 22149283397
noncomputable def c102tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f003fc003f0333c3ccf030fc3cf30303c3cc30000c3c030f0cc3c0f0
noncomputable def c102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc13c307c3ccf0333ccccf3f303c0cf0c30300cf3fc3c00cf3033cf0c
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c102tll c102tlr
noncomputable def c102trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e3f03833f20c3c83cf20ffc8ffc100cc80fc10cf04f3c10ff040f32
noncomputable def c102trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff03000fcfc033ff38f0033cc0cf0ce3f3383f0e3cc380f0e3fc38f3ce
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c102t⟩
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tll.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tlr.values = true := by
  decide +kernel
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trl.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trr.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 23429283397
noncomputable def c103tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f0003300c03c30f000c3030ccc03f0
noncomputable def c103tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07cc10f04fc1cf300c10c3330cc330cc1
noncomputable def c103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c103tll c103tlr
noncomputable def c103trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338f0efc380ce303bc0e03c8cf23fc830e
noncomputable def c103trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffc0c03f30ffc03ff38003300cf03
noncomputable def c103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c103trl c103trr
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103tll_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tll.values = true := by
  decide +kernel
theorem c103tlr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tlr.values = true := by
  decide +kernel
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c103tll c103tlr (by decide +kernel) c103tll_closed c103tlr_closed
theorem c103trl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103trl.values = true := by
  decide +kernel
theorem c103trr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103trr.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c103trl c103trr (by decide +kernel) c103trl_closed c103trr_closed
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 24709283397
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c30303f0cfc000cccc00f000c30300cc30f0
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233c83c13f07fc10304cc1cc330cccf33cc1
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0c003300fc03fc3bccef03830e3c3bfce
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0f0c03f30fccff
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
