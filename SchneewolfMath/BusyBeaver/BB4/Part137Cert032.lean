import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2185M : Machine 4 := unpackMachine4 9893435217
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcfd3fff40f3d000f40c3d3c3f7f3f0fffc3fc30000c3f030ffcc000c1
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf0c03c3c0f0fc3cff3e003ccf03e0c3c83cf23f0f80cf3
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 10213435217
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33203cf4f0fd3fff7fff0000c3f030fcfc000c1
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c0ff30cf3c0cf30f3c8f03e3fcf803f3
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 10405435217
noncomputable def c2187t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c33cf3c0f803320c3c80f3e00ff400c13c3f433f0000c3f0300ffc00ffd
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2187t⟩
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187t.values = true := by
  decide +kernel
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 10661435217
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f7fff0003040cc10cfc3f3f0000c3f03003cc03ff0
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cff3e03f0c33cf0f3c8f03e3fff403320c3c80f3e
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 10853435217
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd3fff4f0fdfffc000c13f3f433f0fcfc3fc30000c3f030ffcc03ff0
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf0300c0f0303f0c0f3e3fcf8f03e0c3c83cf23f0f80003
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 11173435217
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf03cf830f23c0f80ff303ff400c13c3f433f0000c3f0300ffc00332
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 11493435217
noncomputable def c2191t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30cf3cf03e00cc830f203cf800c13c3f433f0000c3f0300ffc00ffd
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2191t⟩
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191t.values = true := by
  decide +kernel
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 11621435217
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffd003040cc13c3f7f3f0000c3f03003cc3fff0
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c0f0f0cf3cff3e0c3c83cf23c0f80c03
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 11813435217
noncomputable def c2193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30f23c0f8f0fd000c3f030003040332
noncomputable def c2193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c0f0f0033c03c300c0c0f030030c000f
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c2193t⟩
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tl.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tr.values = true := by
  decide +kernel
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 11941435217
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff400c13c3f4fcfdffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0300c0f0f0cf3cfc3e0c3c83cf23c0f8ff3e
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 12133435217
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff400c13c3f4fcfdffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c0c0303c3c33cf3f0f8ff3e0c3c83cf23c0f80003
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 12325435217
noncomputable def c2196tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc043ff0fffc033f0000c3f0300fcc3f3f0
noncomputable def c2196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff43cfd0cff4f0fd0cf043fc10c3f40cfd
noncomputable def c2196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2196tll c2196tlr
noncomputable def c2196trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf80c3e03cf83cf23fff403320c3c8f03e
noncomputable def c2196trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c33cf03f3c0f0f03ccc03f303fcc03cf
noncomputable def c2196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c2196trl c2196trr
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2196t⟩
theorem c2196tll_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tll.values = true := by
  decide +kernel
theorem c2196tlr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tlr.values = true := by
  decide +kernel
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2196tll c2196tlr (by decide +kernel) c2196tll_closed c2196tlr_closed
theorem c2196trl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196trl.values = true := by
  decide +kernel
theorem c2196trr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196trr.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c2196trl c2196trr (by decide +kernel) c2196trl_closed c2196trr_closed
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 12453435217
noncomputable def c2197tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c2197tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff4f3fdfcff4fcfd00304f0fdfc3f7fcfd
noncomputable def c2197tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c2197tlll c2197tllr
noncomputable def c2197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccccfc33ff0cc0c333c0cff0330f0cc00333ccf8ff3e3c0f803320c3c83cf23f0f83033
noncomputable def c2197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c2197tll c2197tlr
noncomputable def c2197trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cff0f33f3cfff33fcccc3f333fcccf0f3
noncomputable def c2197trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cf00ffc03c000ffcfccfff3fffcc300f
noncomputable def c2197trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c2197trll c2197trlr
noncomputable def c2197trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3c3fcf3ff3cf3cfff33c33cffcf3fff0f0fc3cff0ffcc3cfc0fff03cf30f03c3ff0cf
noncomputable def c2197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15375) c2197trl c2197trr
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2197t⟩
theorem c2197tlll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlll.values = true := by
  decide +kernel
theorem c2197tllr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tllr.values = true := by
  decide +kernel
theorem c2197tll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c2197tlll c2197tllr (by decide +kernel) c2197tlll_closed c2197tllr_closed
theorem c2197tlr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlr.values = true := by
  decide +kernel
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c2197tll c2197tlr (by decide +kernel) c2197tll_closed c2197tlr_closed
theorem c2197trll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trll.values = true := by
  decide +kernel
theorem c2197trlr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trlr.values = true := by
  decide +kernel
theorem c2197trl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c2197trll c2197trlr (by decide +kernel) c2197trll_closed c2197trlr_closed
theorem c2197trr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trr.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15375) c2197trl c2197trr (by decide +kernel) c2197trl_closed c2197trr_closed
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 12645435217
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff400c13c3f4fcfdffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf030cc0f0f0cf3cfc3e0c3c83cf23c0f8ff3e
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 12709435217
noncomputable def c2199tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03fcc3ff303cfc0fc30000c0f030fc0c3fc30
noncomputable def c2199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff4fcfd0fff4f0fdfffc000c10c3f43cfd
noncomputable def c2199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2199tll c2199tlr
noncomputable def c2199trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0f8f03e0f0f83cf2003c830f2033c8303e
noncomputable def c2199trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c33cf03f3c0f0f3fcf80c3303ccc03cf
noncomputable def c2199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c2199trl c2199trr
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2199t⟩
theorem c2199tll_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tll.values = true := by
  decide +kernel
theorem c2199tlr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tlr.values = true := by
  decide +kernel
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2199tll c2199tlr (by decide +kernel) c2199tll_closed c2199tlr_closed
theorem c2199trl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199trl.values = true := by
  decide +kernel
theorem c2199trr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199trr.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c2199trl c2199trr (by decide +kernel) c2199trl_closed c2199trr_closed
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 12773435217
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffd00cc800c13c3f4fcfdffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c03f303fcc0f0f3fcf80c330f3c8f03e3f0f800f3
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 14117435237
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c133f7cfd3333ccc00c3c30c0300c1
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcf23ccbf3233cbc3e
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 14117435337
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fccf330fccfc3030c3c30ccc3033ff00033f3000c3c30f3c3c0c
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffffffbf3ef3f83ff3fc833233c8ffd33f7cfdfff7c3e
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 14117435437
noncomputable def c2203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0f833233c83ff33f7cfc0307c3c00c3c3033f3cfd
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2203t⟩
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  decide +kernel
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 14117435457
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040c1f0f4cfc00c3c30f0f3cfc
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3e0cc8cf230f8cff
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 14117435477
noncomputable def c2205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3e0cc8cf20ffc0c133f4cfc00c3c30f3f3cfd
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2205t⟩
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  decide +kernel
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 14117435497
noncomputable def c2206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccf2f0f83fff3f40c133f4cfc00c3c30f3f0332
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2206t⟩
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  decide +kernel
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 14117435537
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff3fcbc3ef3f433233cbcfe
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 14117435577
noncomputable def c2208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcffef0f83fefff833233f7cfdf3f0030f0c0cfc0304cf2
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2208t⟩
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  decide +kernel
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 14117435597
noncomputable def c2209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3e0cc8cf20ffc0c133f4cfc00c3c30f3f3cfd
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2209t⟩
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  decide +kernel
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 15397435217
noncomputable def c2210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccf2f0f83ff33f7cfd00c3c300304332
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2210t⟩
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  decide +kernel
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 16677435237
noncomputable def c2211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc333c00cfc030f0ccfc0c0f0f0000c30030f00c3f0f0
noncomputable def c2211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3320cff4f3fdfcff4f0fdf0304f0c1fc307f0fd
noncomputable def c2211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2211tll c2211tlr
noncomputable def c2211trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f8f33efccf8f0fe3c0fbf03efccc830f2fc3c8333e
noncomputable def c2211trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff03ffc3fff3fffcf3ff3cffbf3fe0cffff3ff
noncomputable def c2211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2211trl c2211trr
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2211t⟩
theorem c2211tll_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tll.values = true := by
  decide +kernel
theorem c2211tlr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tlr.values = true := by
  decide +kernel
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2211tll c2211tlr (by decide +kernel) c2211tll_closed c2211tlr_closed
theorem c2211trl_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211trl.values = true := by
  decide +kernel
theorem c2211trr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211trr.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2211trl c2211trr (by decide +kernel) c2211trl_closed c2211trr_closed
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 16677435257
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f700100c3c30f0300c1
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe0cc8cf2f0fbcfe
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 16677435277
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccbcfdc0c8c3203070c100c3c30f030cfd
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcfe0fff3fff3cbc3e3ccbf3233c8cfe
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 16677435337
noncomputable def c2214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfe33cbc3ef3fbcfd0304cfd3030030f0c000cf030332
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2214t⟩
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  decide +kernel
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 16677435357
noncomputable def c2215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8cfdf3f43320304c3d00c3c30f033c3d
noncomputable def c2215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0f8cfef3f8cff
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2215t⟩
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  decide +kernel
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 16677435377
noncomputable def c2216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33f8c3ef0fbcfe0cc8cfdf3f7c0c00c3c300304cf2
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2216t⟩
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  decide +kernel
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 16677435397
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbcfdf0c80c100c3c30f030cfd
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3ff0f8cfef3fbc3f
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 16677435437
noncomputable def c2218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3e33f83ff0cc8cfdf3f7c3c00c3c300304cf2
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2218t⟩
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  decide +kernel
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 16677435457
noncomputable def c2219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfe30fbc3ef3f833233f7cfdf004030f0c3c3c0304cf2
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2219t⟩
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  decide +kernel
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 16677435477
noncomputable def c2220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33f8cf2f0fbcfef0c8cfdf3f7c3c00c3c300304332
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  decide +kernel
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 16677435537
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04cfd3ff3ffc0304cfcf3f03f000c3c30f0f03fc
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfe0cc8cf23fcbcfe
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 16677435557
noncomputable def c2222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3e33f83ff0cc8cfdf3f7c3c00c3c300304cf2
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2222t⟩
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  decide +kernel
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 16677435577
noncomputable def c2223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3e33f83ff0cc8cfdf3f7c3c00c3c300304cf2
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2223t⟩
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  decide +kernel
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 16677435597
noncomputable def c2224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33fbcfef3fccf2f3f43320304030f0c3c3c33f7c3e
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2224t⟩
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  decide +kernel
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 18021435217
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f2fcff403320cff4f0fdfc3f4f3fd3c307f0f000307f030000c3c0303c3c3f0c1
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3ffffc3fff03f3c3fff33e0ccf8f33efc00c33ff
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 18085435217
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f3f4c32f0c80c100c3c30c004cfd
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fbc03f0ffcff
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 18149435217
noncomputable def c2227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320cc8cfdf3f40c100c3c30c307032
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff00fc3f33cbcf2f0f8cff
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2227t⟩
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tl.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 18213435217
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32c304cfd00c3c300307cfd
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff00fc3ff0f8003c00ccff
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 18405435217
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfd0cc8c3d00c3c300307c3d
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff00cc3ff0fccff
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 18469435217
noncomputable def c2230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff00fc3ff3fcc3e0cc8cf233f4030f0c00c1f3f7c3e
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2230t⟩
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  decide +kernel
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 18533435217
noncomputable def c2231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff30ffc3ff3ffc3e0cc8cf233f4030f0c00c1f3f7c03
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2231t⟩
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  decide +kernel
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 18661435217
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff33cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 18725435217
noncomputable def c2233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbcfd0cc80c100c3c30f004cfd
noncomputable def c2233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fbc33f0ffcff
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2233t⟩
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tl.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tr.values = true := by
  decide +kernel
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 18789435217
noncomputable def c2234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fccf2f0c833233f4030f0c00c1f3f7c3e
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2234t⟩
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  decide +kernel
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 18853435217
noncomputable def c2235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff33cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2235t⟩
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  decide +kernel
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 19045435217
noncomputable def c2236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff33cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2236t⟩
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  decide +kernel
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 19173435217
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff33cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 20517435237
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f833ff3c3f403320c3c803cc03f30000c000c3f0300033000c1
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 20517435297
noncomputable def c2239tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1da000ea940768debaa50000000c804ed48075b643b52f5d6d90000572b2013b5201bd7600000eb95c00000bae57000000eb381c00000000600ed480001800000bace070ed4bd6f5d8
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6a6c37adf5da9b2deb7d70020f5d733c003bd759b7002001d733da9b00037d701dabae52b8003d72b69201da3ae52b8076800048e00000190e080006564382000e000da4800380759b7
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31857752741) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xbae475cbd7500eaf5bc037d72b5bd637ac0018000), (unpackWindows 4 3 5 0x1da76a40038000), c2239t⟩
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tl.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31857752741) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 20517435337
noncomputable def c2240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f33ccc0f30f0cf03030cfc3000c0fc3ff0fcc0030f0c0330f3c0c0c
noncomputable def c2240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcfef0fbf3efff8cf2fff4332f3f40c10f04cfd3ff4ff2
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2240t⟩
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  decide +kernel
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 20517435377
noncomputable def c2241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fd3cff7ffccfcf300fcc00307fff0fc033f0f0000c3f030fcfc3f0cc
noncomputable def c2241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffcf3fe3fcf8f0fe3fff83ff23c0f830f200cc80f320cfc8f33e
noncomputable def c2241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2241tl c2241tr
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2241t⟩
theorem c2241tl_closed : every (GhostNGram.checkLocal c2241M c2241S 2) c2241tl.values = true := by
  decide +kernel
theorem c2241tr_closed : every (GhostNGram.checkLocal c2241M c2241S 2) c2241tr.values = true := by
  decide +kernel
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 2) c2241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2241tl c2241tr (by decide +kernel) c2241tl_closed c2241tr_closed
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 20517435437
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff3fcbc3ef3f433233cbcfe
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 20517435457
noncomputable def c2243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd0f07c010307c3d3ff3cfc0ff03f000c3c30f0f3ffc
noncomputable def c2243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffff8cff0ffcc3ef0f8cf2fff43323fcbcfe
noncomputable def c2243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2243tl c2243tr
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2243t⟩
theorem c2243tl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tl.values = true := by
  decide +kernel
theorem c2243tr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tr.values = true := by
  decide +kernel
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2243tl c2243tr (by decide +kernel) c2243tl_closed c2243tr_closed
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 20517435477
noncomputable def c2244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00c10f07cfc0ff03f000c3c30f0f0ffc
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfe0cc8cf23fcbcfe
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2244t⟩
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 20517435497
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff00cc830f23c0f800c1000c3f03003ff0f0fd
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 20517435537
noncomputable def c2246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff3fcbc3ef3f433233cbcfe
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2246t⟩
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tl.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tr.values = true := by
  decide +kernel
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 20517435557
noncomputable def c2247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd3cff7fffc003040fc1fc3f3f3fc000c3f030fc0f00ffc
noncomputable def c2247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffcf0fe3cff8fffe0cfc83ff200cc80f320c3c8f03e
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2247t⟩
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tl.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tr.values = true := by
  decide +kernel
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 20517435577
noncomputable def c2248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40c13ff3ffc0f04cfcf3f03f000c3c30f0f03fc
noncomputable def c2248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0ffccfef3f8ff233c83f2f0f83fe
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2248t⟩
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  decide +kernel
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 21925435217
noncomputable def c2249t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc30cffc03320c3c8f03e3c3f403fd000c3f030003040ffd
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2249t⟩
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249t.values = true := by
  decide +kernel
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 22181435217
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd003040cc13c3f7f3f0000c3f03003cc3fff0
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc0fc30cffcf03e00cc830f20f3c8ff3e
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 22373435217
noncomputable def c2251tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd3fff400c13c3f4fcfdffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2251tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc0c0303c0c0fc33f0f8ff3e0c3c83cf23c0f80003
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2251t⟩
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251tl.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251tr.values = true := by
  decide +kernel
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 22693435217
noncomputable def c2252t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc30f23c0f80ff33c3f40ffd000c3f030003040332
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2252t⟩
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252t.values = true := by
  decide +kernel
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 23013435217
noncomputable def c2253t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc30f23c0f80ff33c3f40ffd000c3f030003040332
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2253t⟩
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253t.values = true := by
  decide +kernel
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 23077435237
noncomputable def c2254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc800c1c0304f0fd3033033cc000c3f030c003333cc
noncomputable def c2254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ffc3ff8cffe0cffcf03e30cc830f2cc3c80ffe
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2254t⟩
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tl.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tr.values = true := by
  decide +kernel
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 23077435277
noncomputable def c2255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3323c0cbf032300c8f0fdfc3f73032fcf3333cc3cf33300c000c3f0300cf3000c1
noncomputable def c2255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff0cffcfffeffffb33ff0fff8cffef3ffbc0fe3c0f8c0fe03ffb3ffe
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2255t⟩
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tl.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tr.values = true := by
  decide +kernel
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 23077435337
noncomputable def c2256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03000c3033cf000c3c30fcc3ff0
noncomputable def c2256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7fcc0307ccc3c33f0c3330fcc
noncomputable def c2256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2256tll c2256tlr
noncomputable def c2256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcffef3f83fefffbf3e3fcbc3e33c8ffdfff43320fc8cfe
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2256t⟩
theorem c2256tll_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tll.values = true := by
  decide +kernel
theorem c2256tlr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tlr.values = true := by
  decide +kernel
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2256tll c2256tlr (by decide +kernel) c2256tll_closed c2256tlr_closed
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tr.values = true := by
  decide +kernel
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 23077435397
noncomputable def c2257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c2257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbffd0cc80f233f7cfd3f33fcc0304ffd
noncomputable def c2257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2257tll c2257tlr
noncomputable def c2257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8cfef3f83fe3cfbf3e3fc8c3ef0f80fe
noncomputable def c2257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcfc3ff3ffc33f00fcc3ff0fcf3f
noncomputable def c2257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2257trl c2257trr
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2257t⟩
theorem c2257tll_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tll.values = true := by
  decide +kernel
theorem c2257tlr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tlr.values = true := by
  decide +kernel
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2257tll c2257tlr (by decide +kernel) c2257tll_closed c2257tlr_closed
theorem c2257trl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trl.values = true := by
  decide +kernel
theorem c2257trr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trr.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2257trl c2257trr (by decide +kernel) c2257trl_closed c2257trr_closed
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 23077435437
noncomputable def c2258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ccbffc0304cfd33f3cfc00c3c30f0f0ffc
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe0fc8ff2f0f83fe
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2258t⟩
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 23077435457
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff433233f40c1f0f7cfdfff3cfc3ff3c3c00c3c3033f3c01
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffffe33fc3ff0ff8cfef3f8c3e0fc8ff2f0f8ffe
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 23077435477
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83320304cfdf3f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe0fc8ff2f0f83fe
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 23077435537
noncomputable def c2261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40c13ff3ffc0f04cfcf3f03f000c3c30f0f03fc
noncomputable def c2261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0ffccfef3f8ff233c83f2f0f83fe
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2261t⟩
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tl.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tr.values = true := by
  decide +kernel
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 23077435577
noncomputable def c2262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ccbffc0304cfd33f3cfc00c3c30f0f0ffc
noncomputable def c2262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe0fc8ff2f0f83fe
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2262t⟩
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tl.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tr.values = true := by
  decide +kernel
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 23077435597
noncomputable def c2263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8cf20304cfdf3f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c2263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3fe3ff8cfe3fcbc3ef3fbffe
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2263t⟩
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tl.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tr.values = true := by
  decide +kernel
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 24485435217
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff0c3c8f03e03f0c03fd03ff400c1000c3f0303c3f40332
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 24613435217
noncomputable def c2265t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff03ffcf03e03f0c03ff3c3f40332000c3f0300030430f2
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2265t⟩
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265t.values = true := by
  decide +kernel
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 24741435217
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffd003040cc13c3f7f3f0000c3f03003cc3fff0
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff03ffcff3e0c3c83cf23c0f80fc3
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 24933435217
noncomputable def c2267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffd00cc800c13c3f4fcfdffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc0f0303f0c33ff3fcf800030f3c8f03e3f0f80c03
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2267t⟩
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tl.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tr.values = true := by
  decide +kernel
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 25125435217
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff0c3c8f03e03fcc33fd0fff400c1000c3f0303c3f40332
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 25253435217
noncomputable def c2269t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffcf03e03fcc33ff3c3f40332000c3f0300030430f2
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2269t⟩
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269t.values = true := by
  decide +kernel
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 25573435217
noncomputable def c2270t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf03e03fcc33ff3c3f40332000c3f0300030430f2
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2270t⟩
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270t.values = true := by
  decide +kernel
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 40483217
noncomputable def c2271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3e33c8c3e0304030f004332
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2271t⟩
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  decide +kernel
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 110883237
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbcc10ccb33203070c100c3030c030cc1
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc30cfb33e33cbcf2f0f8f3e
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 110883257
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320ccb032f30403230c80c1c30700c00c30300004cc1
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33cfbf3ef00fc3e0cf8cf23ccbf32f3cb33e
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 110883277
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb33200c8c32f0cb0c1330700c00c30300307cc1
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcfbc03f0f833efcc8cf2f3cb33e
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 110883297
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbcc10ccb33203070c100c3030c030cc1
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c003f00ccc3ccf8f3ef3cbc3e0cfbf3e
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 110891337
noncomputable def c2276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340c13307cc1f0c000c00c303030c300c
noncomputable def c2276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc3f0f833ef33433233c8f3e
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2276t⟩
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  decide +kernel
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 110899337
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3040010307c3000c303030c300c
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf3340cdf30400dc0370cd
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2277tll c2277tlr
noncomputable def c2277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03330cf3e0cfb33efcfbcf2fcc8cf2ccc8c32f0c83323ccbc3e
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tr.values = true := by
  decide +kernel
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 110907337
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332f334332c337cc10334ccdc30700c0304c3000c3030f0c0cc1
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3300cf3efcfbc030cfb03ef0fbcf2fcc8cf200fb33e
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 110931337
noncomputable def c2279tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00cf33c0000cfccc3c3303ccc3c0f03f0c00c30f30c0f030000c3c030fc0c3fc30
noncomputable def c2279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc1f0333cccc3cc33c30c0cc33f30cff0303c0c3f0300c0c3c033f00cf3030030c
noncomputable def c2279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c2279tll c2279tlr
noncomputable def c2279trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03e0c3c83cf2ff3343ccd3f33403323c337f3c10c337fcc1fc304fcc13cf07f0cd
noncomputable def c2279trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3c3ff30cf3c3fc30ff3033c30cfcc3fc00cff3effcfbf33e0ccf8f33e0fcfbfc03
noncomputable def c2279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c2279trl c2279trr
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xfcf0c0), c2279t⟩
theorem c2279tll_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tll.values = true := by
  decide +kernel
theorem c2279tlr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tlr.values = true := by
  decide +kernel
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c2279tll c2279tlr (by decide +kernel) c2279tll_closed c2279tlr_closed
theorem c2279trl_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279trl.values = true := by
  decide +kernel
theorem c2279trr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279trr.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c2279trl c2279trr (by decide +kernel) c2279trl_closed c2279trr_closed
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 110939337
noncomputable def c2280tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3303f0c3fc30f0cc3f030000c3c0303c0c3cc30
noncomputable def c2280tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc01f0333cccc00007cc0cf03c3ccf0f0033c30c
noncomputable def c2280tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c2280tlll c2280tllr
noncomputable def c2280tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00dfcf04000d0c037fcc13c307f0c13f304f3c1
noncomputable def c2280tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc34330d3cc37fc0d030343c0d3f034030d
noncomputable def c2280tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c2280tlrl c2280tlrr
noncomputable def c2280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2280tll c2280tlr
noncomputable def c2280trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032000c830323c0c8fccd3c337f0cd0f337fccd
noncomputable def c2280trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf20c3cbf0f20f3c8f3323f0cbfc3200ccbf332
noncomputable def c2280trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c2280trll c2280trlr
noncomputable def c2280trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3efccf83f3e3fcf8333efc0f8fc3eff0f8f33e
noncomputable def c2280trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0ffcc33cf0ff0c3ff00ff3033c30cfcc3
noncomputable def c2280trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c2280trrl c2280trrr
noncomputable def c2280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2280trl c2280trr
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xfcf0c0), c2280t⟩
theorem c2280tlll_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlll.values = true := by
  decide +kernel
theorem c2280tllr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tllr.values = true := by
  decide +kernel
theorem c2280tll_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c2280tlll c2280tllr (by decide +kernel) c2280tlll_closed c2280tllr_closed
theorem c2280tlrl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlrl.values = true := by
  decide +kernel
theorem c2280tlrr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlrr.values = true := by
  decide +kernel
theorem c2280tlr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c2280tlrl c2280tlrr (by decide +kernel) c2280tlrl_closed c2280tlrr_closed
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2280tll c2280tlr (by decide +kernel) c2280tll_closed c2280tlr_closed
theorem c2280trll_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trll.values = true := by
  decide +kernel
theorem c2280trlr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trlr.values = true := by
  decide +kernel
theorem c2280trl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c2280trll c2280trlr (by decide +kernel) c2280trll_closed c2280trlr_closed
theorem c2280trrl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrl.values = true := by
  decide +kernel
theorem c2280trrr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrr.values = true := by
  decide +kernel
theorem c2280trr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c2280trrl c2280trrr (by decide +kernel) c2280trrl_closed c2280trrr_closed
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2280trl c2280trr (by decide +kernel) c2280trl_closed c2280trr_closed
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 110947337
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334cc1f3040cdf0c300c00c303030c00c1
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcfbc03330c33e0cc8cf2f0f8f3e
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 110971337
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f304c0cf0300c1f0c000c00c303030c300c
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcfbc0333cbc3e33f7cfd0cc833e
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 110979337
noncomputable def c2283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fd3307cc130f700cf004c3000c3030f0c00c1
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcfbc0330fbc3ef3f433233c833e
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2283t⟩
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  decide +kernel
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 110987337
noncomputable def c2284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cc1f3040fdf0c300c00c303030c00c1
noncomputable def c2284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc3f0f833e0cc8cf230f8f3e
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2284t⟩
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tl.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tr.values = true := by
  decide +kernel
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 111011337
noncomputable def c2285tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc0fc30ff0c3c330fc0c00c30000c3c0303c0c3cc30
noncomputable def c2285tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33c3c3f0f3fc3ff3003cc3cf303fcc3c0f0
noncomputable def c2285tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c2285tlll c2285tllr
noncomputable def c2285tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30fc0cff033c30c03033cc0c0c030f00cfc0303c0c
noncomputable def c2285tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cc00f33c3cc0cf33c0cc0fc30ff0cffc33cccc
noncomputable def c2285tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249612) c2285tlrl c2285tlrr
noncomputable def c2285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245772) c2285tll c2285tlr
noncomputable def c2285trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff07fcc13cf07f3c1fc3040cc1f3f3000c13c304fcc1
noncomputable def c2285trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf2ff3f403320c3c83cfd0c3f4f0fdfc3f4fcfd
noncomputable def c2285trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262081) c2285trll c2285trlr
noncomputable def c2285trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc033fcfbff3efc00ff33e3f0f8333e3ccf83f3e
noncomputable def c2285trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc33cf0ff3c33ff0cfcc3ffc0cf0c3fc30ffcc3
noncomputable def c2285trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258819) c2285trrl c2285trrr
noncomputable def c2285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2285trl c2285trr
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2285t⟩
theorem c2285tlll_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tlll.values = true := by
  decide +kernel
theorem c2285tllr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tllr.values = true := by
  decide +kernel
theorem c2285tll_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c2285tlll c2285tllr (by decide +kernel) c2285tlll_closed c2285tllr_closed
theorem c2285tlrl_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tlrl.values = true := by
  decide +kernel
theorem c2285tlrr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tlrr.values = true := by
  decide +kernel
theorem c2285tlr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249612) c2285tlrl c2285tlrr (by decide +kernel) c2285tlrl_closed c2285tlrr_closed
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245772) c2285tll c2285tlr (by decide +kernel) c2285tll_closed c2285tlr_closed
theorem c2285trll_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285trll.values = true := by
  decide +kernel
theorem c2285trlr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285trlr.values = true := by
  decide +kernel
theorem c2285trl_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262081) c2285trll c2285trlr (by decide +kernel) c2285trll_closed c2285trlr_closed
theorem c2285trrl_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285trrl.values = true := by
  decide +kernel
theorem c2285trrr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285trrr.values = true := by
  decide +kernel
theorem c2285trr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258819) c2285trrl c2285trrr (by decide +kernel) c2285trrl_closed c2285trrr_closed
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2285trl c2285trr (by decide +kernel) c2285trl_closed c2285trr_closed
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 110883357
noncomputable def c2286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8cc1f3043323007c0100c3030c0300c1
noncomputable def c2286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330cf3e30fbc3e0cfbf3e
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2286t⟩
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tl.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tr.values = true := by
  decide +kernel
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 110883377
noncomputable def c2287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcc130c80c100c3030c030cc1
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330cf3e33cbc3e0cfbf3e
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2287t⟩
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tl.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 110883397
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03330ff3e0cf8f3e300ccf2f3043320304030c0c300c3307c3e
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 110891437
noncomputable def c2289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3343323307cc1033703c0304c3000c303000f30c1
noncomputable def c2289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33cfbf3ef00fc3e0cf8cf23ccbf32f3cb33e
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2289t⟩
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tl.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tr.values = true := by
  decide +kernel
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 110899437
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3200cb0320337cc100370cdc3040010304c3000c3030c0f0cc1
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fcfb33e3cfbc03f0f8cf2f3c8f320ccb332fcc833e
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 110907437
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccb0cdf3040cd0cc80c1c304c3000c3030c0f0cc1
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3fcf8c03f00c33eccf803e33cbcf2f0f8f3e
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
