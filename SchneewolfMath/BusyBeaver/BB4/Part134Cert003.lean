import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c336M : Machine 4 := unpackMachine4 4567955217
noncomputable def c336tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c01f3c00013004f3000c0c30f0c3f30
noncomputable def c336tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2f3f4ffdfff40fd00f4c3df0f4cfd
noncomputable def c336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c336tll c336tlr
noncomputable def c336trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303bc0ecc3800e0c0b302c30b00e
noncomputable def c336trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cf0ffc3cc0ff0ccf33fccfc0f
noncomputable def c336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c336trl c336trr
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c336t⟩
theorem c336tll_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tll.values = true := by
  decide +kernel
theorem c336tlr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tlr.values = true := by
  decide +kernel
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c336tll c336tlr (by decide +kernel) c336tll_closed c336tlr_closed
theorem c336trl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336trl.values = true := by
  decide +kernel
theorem c336trr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336trr.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c336trl c336trr (by decide +kernel) c336trl_closed c336trr_closed
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 4580755217
noncomputable def c337tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7cf003070c13cc3f3000c0c30f0c0cf0
noncomputable def c337tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302fff4002c00b3fd33f7cfd0ff4ffd
noncomputable def c337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c337tll c337tlr
noncomputable def c337trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cf03e3c0bf02c30b33e
noncomputable def c337trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3c3ff0f333cc0ffccc00fc03fc0f
noncomputable def c337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c337trl c337trr
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c337t⟩
theorem c337tll_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tll.values = true := by
  decide +kernel
theorem c337tlr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tlr.values = true := by
  decide +kernel
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c337tll c337tlr (by decide +kernel) c337tll_closed c337tlr_closed
theorem c337trl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337trl.values = true := by
  decide +kernel
theorem c337trr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337trr.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c337trl c337trr (by decide +kernel) c337trl_closed c337trr_closed
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 4583955217
noncomputable def c338tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c013c040c13cc3f3000c0c30f0c3cf0
noncomputable def c338tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302fff4002c00bcfd03f70fd33f4ffd
noncomputable def c338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c338tll c338tlr
noncomputable def c338trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf33e00cf03300fb03e3c0bf02c30833e
noncomputable def c338trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03cf0ffc3f00f3ccff33003cc0f
noncomputable def c338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c338trl c338trr
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338tll_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tll.values = true := by
  decide +kernel
theorem c338tlr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tlr.values = true := by
  decide +kernel
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c338tll c338tlr (by decide +kernel) c338tll_closed c338tlr_closed
theorem c338trl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338trl.values = true := by
  decide +kernel
theorem c338trr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338trr.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c338trl c338trr (by decide +kernel) c338trl_closed c338trr_closed
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 4590355217
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fdccff7f0fdcc3f4f0fd033f4f0f000307f030000c0f0300ccc030fd
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f3c33cf00f0cccf3333fc03cf033fc0cfc03e00c08c0c2cc0cc0c33
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 4596755217
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30023ff7ffdf3f40fd33f43fdf3c3f3033c3c3000c0c303cc00c1
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccffc3cccff03ff33303cf0ff0cc03330cf03ecc0b0c2ccf8f33
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 5825555277
noncomputable def c341tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c307cf03030f0c3cc3f3000c0c30f0c0cf0
noncomputable def c341tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0bffdc0083020ff73fdc3f4cfdf3f4ffd
noncomputable def c341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c341tll c341tlr
noncomputable def c341trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c0ccc33fc0b0c200cfc33
noncomputable def c341trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3cccf303fc0fc3cc00fc03f30f
noncomputable def c341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c341trl c341trr
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341tll_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tll.values = true := by
  decide +kernel
theorem c341tlr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tlr.values = true := by
  decide +kernel
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c341tll c341tlr (by decide +kernel) c341tll_closed c341tlr_closed
theorem c341trl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341trl.values = true := by
  decide +kernel
theorem c341trr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341trr.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c341trl c341trr (by decide +kernel) c341trl_closed c341trr_closed
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 5825555337
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f7300c003043330000c03030cc0c0c00c
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c300fcc03c0c33033f40302300ccc0f3
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 5825555477
noncomputable def c343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133c0c3c3cf0f3000c0c30f0c3f30
noncomputable def c343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302cff7c020c0bcfd03f70fd33f43fd
noncomputable def c343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c343tll c343tlr
noncomputable def c343trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cc333cccf033fc0bcc200ccc33
noncomputable def c343trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cf0ffc3fc0f003f00f303f30f
noncomputable def c343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c343trl c343trr
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tll_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tll.values = true := by
  decide +kernel
theorem c343tlr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tlr.values = true := by
  decide +kernel
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c343tll c343tlr (by decide +kernel) c343tll_closed c343tlr_closed
theorem c343trl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trl.values = true := by
  decide +kernel
theorem c343trr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trr.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c343trl c343trr (by decide +kernel) c343trl_closed c343trr_closed
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 5825555537
noncomputable def c344tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0307c0fc00307303c3cfc3f3f0303f033f03ccc3f3300ccc000300c0c33030cccc333f0
noncomputable def c344tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffdc3ff4cffdff3f73cfd3f3f40ffdf33f70cfd333f7c0fdc03f4c0fd033f43cfd
noncomputable def c344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c344tll c344tlr
noncomputable def c344trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0cc3c33cf0cccc33030cf0c33f30cc003330c0bc30200c0b3ffd3fff7fffdc0c08c033
noncomputable def c344trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff033ff30f3033c33cfccc3f300f0cc3f000f303cfc0f30c03cf30f
noncomputable def c344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261171) c344trl c344trr
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c344t⟩
theorem c344tll_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tll.values = true := by
  decide +kernel
theorem c344tlr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tlr.values = true := by
  decide +kernel
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c344tll c344tlr (by decide +kernel) c344tll_closed c344tlr_closed
theorem c344trl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trl.values = true := by
  decide +kernel
theorem c344trr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trr.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261171) c344trl c344trr (by decide +kernel) c344trl_closed c344trr_closed
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 8385555297
noncomputable def c345tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c03033000ccc3c0000c3003333303ccc33030000c030300ccc030f0
noncomputable def c345tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f70cfd003f700fd303f4c30c00304030c330303c0cc0c3300c1
noncomputable def c345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199692) c345tll c345tlr
noncomputable def c345trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c33330ccc033000cf0033030cc0302c0c0b03fd0f3f403fd30ff4c302
noncomputable def c345trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cf0cc3f330f3cc3f00f30c03cc33300ccf0333003cf300f
noncomputable def c345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c345trl c345trr
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c345t⟩
theorem c345tll_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tll.values = true := by
  decide +kernel
theorem c345tlr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tlr.values = true := by
  decide +kernel
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199692) c345tll c345tlr (by decide +kernel) c345tll_closed c345tlr_closed
theorem c345trl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345trl.values = true := by
  decide +kernel
theorem c345trr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345trr.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c345trl c345trr (by decide +kernel) c345trl_closed c345trr_closed
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 9665555257
noncomputable def c346tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc007c0cfc300013cc3f3000c0c30f0c3cf0
noncomputable def c346tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3cf7f3d03f4c3d03070c100f7c3d
noncomputable def c346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c346tll c346tlr
noncomputable def c346trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccf02fc08033300bc023ff7ffd0008302
noncomputable def c346trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03cf0ffc3c00f3ccff33f3ccc0f
noncomputable def c346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c346trl c346trr
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c346t⟩
theorem c346tll_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tll.values = true := by
  decide +kernel
theorem c346tlr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tlr.values = true := by
  decide +kernel
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c346tll c346tlr (by decide +kernel) c346tll_closed c346tlr_closed
theorem c346trl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346trl.values = true := by
  decide +kernel
theorem c346trr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346trr.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c346trl c346trr (by decide +kernel) c346trl_closed c346trr_closed
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 9665555277
noncomputable def c347tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc33cf0f030f3000c0c30f0c3f30
noncomputable def c347tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3d00f4c3df0f7f3d
noncomputable def c347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c347tll c347tlr
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cf0ffc3cc0ffccfcf3f03fc3300ccc33cc0bffdc008302c308f33
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c347t⟩
theorem c347tll_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tll.values = true := by
  decide +kernel
theorem c347tlr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tlr.values = true := by
  decide +kernel
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c347tll c347tlr (by decide +kernel) c347tll_closed c347tlr_closed
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 9665555297
noncomputable def c348tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03d3c3c3f00c00307f030000c330303c0c03330
noncomputable def c348tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f7333df03f40c3dcc0f4f03dfc0f4333d
noncomputable def c348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c348tll c348tlr
noncomputable def c348trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03300c0bc033cc0cc33fd3c3f7f0fd033f733fd
noncomputable def c348trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33ff00f0cc3f300f030cc33333c3ccf00f
noncomputable def c348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c348trl c348trr
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c348t⟩
theorem c348tll_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tll.values = true := by
  decide +kernel
theorem c348tlr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tlr.values = true := by
  decide +kernel
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c348tll c348tlr (by decide +kernel) c348tll_closed c348tlr_closed
theorem c348trl_closed : every (GhostNGram.checkLocal c348M c348S 2) c348trl.values = true := by
  decide +kernel
theorem c348trr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348trr.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c348trl c348trr (by decide +kernel) c348trl_closed c348trr_closed
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 9665555337
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf7c3d3cf403dfc300c130f4c0cf3c000c3cc003030c3c30fcc3c0c
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cf0ffc3cc0ffccfcf3f03fc3300ccc33fff4cfdf3f4ffd0c08f33
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 9665555397
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd3cf7f3d30f40c100f7c3df033f30f3c3c3000c0c303cc3f0c
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf3c3ff0f303ff33f3cfc0ff0cc03330cfffdf3f4ffd0c08f33
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 9665555477
noncomputable def c351tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3cf0f0f0f3000c0c30f0c3f30
noncomputable def c351tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3d00f4c3df0f7f3d
noncomputable def c351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c351tll c351tlr
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cf0ffc3cc0ffccfcf3f03fc3300ccc33fc0bffdf008302f308f33
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c351t⟩
theorem c351tll_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tll.values = true := by
  decide +kernel
theorem c351tlr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tlr.values = true := by
  decide +kernel
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c351tll c351tlr (by decide +kernel) c351tll_closed c351tlr_closed
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 9665555537
noncomputable def c352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf03f0ffc3c3c3cc3f3000c0c30f0c3cf0
noncomputable def c352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0f0403d30f7ffcf3f03fc3ff00c1
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c352tll c352tlr
noncomputable def c352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc30200ccc33f3f4ffdfcf40fd33f7ffd
noncomputable def c352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0ffccfcf3ffcfc0f
noncomputable def c352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c352trl c352trr
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c352t⟩
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tll.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tlr.values = true := by
  decide +kernel
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352trl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352trl.values = true := by
  decide +kernel
theorem c352trr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352trr.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c352trl c352trr (by decide +kernel) c352trl_closed c352trr_closed
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 9665555597
noncomputable def c353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3cf0f0f0f3000c0c30f0c3f30
noncomputable def c353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7f3d03f433d00f4c3df0f4f3d
noncomputable def c353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c353tll c353tlr
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f333fc0ff3ccc0f3c3ff33f0ccf3300ccffdfff430230cccf3
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c353t⟩
theorem c353tll_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tll.values = true := by
  decide +kernel
theorem c353tlr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tlr.values = true := by
  decide +kernel
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c353tll c353tlr (by decide +kernel) c353tll_closed c353tlr_closed
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 14785555277
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f40c103f7cfdf033f30f3c3c3000c0c303cc3f0c
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ff3ffc3ffcccc3f3cfcc33f0cf0c20c0b30200ccf33
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 14785555337
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c030400c3033c0c3cc3f3000c0c30f0c3cf0
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3ff3fcc3ff0fcf3ffff430233f7cfd3ff4033
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 14785555477
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfcf00c103f7f30f3c3c3000c0c303cc3c3c
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3ff3fcc3ff0fcf3ffc0bcc2fff7c020c08033
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 14785555537
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffc0ff0ffc33f3c3cfcf3cfc0fc3f30f3c3c3000c0c303cc3ff0
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3f0c08ffdfff4cfd0f040fdf3f4033
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 16068755217
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc040c10fc33f0f004f3003c0c3000c3030ccc30f0
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f0c38f0e00cc0fd0c08fc1f3043c1ff04c0e
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 16071955217
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c304f010c07301fc070013004f3000c0c300007c01
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3c3803300fcf020038c0203f40020c08c0e
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 16075155217
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f433fdfc0f4f0fdfc3f7f001003043330000c3f0303c3c0f0c1
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfcf0ff030cc3333fc0fc330e3c0ccf00e00c08c0c2fc03bf033
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 16087955217
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fdfc3f7f03d0c0f4f03d030f7f001003043330000c3f0303c3c0f0c1
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfcf0ff030cc3333fc0fc330e3c0ccf00e0cff40302fc03bf033
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 16091155217
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03330fcc0e0c0800e3c380fd0307cc1f00403030c0f30fc04002
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 16094355217
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc13c07f010304c0100c0c303cc3c01
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fcf0e0c0800e3038033
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 16100755217
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f4f0c1fc0f4f0fd3c3c3f001000c3f0300ccc000c1
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fc0c33fc0fc333ffc0f8333e0cff403023c0fbf033
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 16103955217
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3cf830230f8033f307f010304f3000c0c30f0040fd
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 16107155217
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1f307c0100c0c303cc3f01
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03330fcc3e0c0bf02f308f3e
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 16119955217
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3cf830230f8033f307f010304f3000c0c30f0040fd
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 16123155217
noncomputable def c368tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b3a800363105d636666f40000c91ba5000197c6e9573a80036310012fcbe26000000032010000000060000480648980012ccbe2601758003611
noncomputable def c368tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xbbf2fcae05d63665f380003f2f302002e01b32b800bb32fcaeaceb97e66f40000064302acea36666f4175e5f99bd5ceb97e66f4000332f302
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1596265699773) c368tll c368tlr
noncomputable def c368trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2759bf2fcd600003665f7aeb9b32fcd69d66ccbf35aeb9bf2fcd6aceb97e5f3aeb9806ccd6acea3665f38175e5f97ce5ceb97e5f3a759806ccd6
noncomputable def c368trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2eb9bf2fae79d66fcbeb9e759806cae7bae6ccbeb9e759b32fae7002eccbd71c00bbf2f5c70000321920c00065e6483002e019171eeb9806cae7
noncomputable def c368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106928094) c368trl c368trr
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1596265699278) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcbf23665f97b32f00d801900018000), (unpackWindows 7 3 5 0x5eb3aae759d6775cc1758000), c368t⟩
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tll.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tlr.values = true := by
  decide +kernel
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1596265699773) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368trl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368trl.values = true := by
  decide +kernel
theorem c368trr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368trr.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106928094) c368trl c368trr (by decide +kernel) c368trl_closed c368trr_closed
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1596265699278) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 17345555217
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffc0bcc200cc0fdf008f3000c0c300304302
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 18625555277
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f40c103f7cfdf033f30f3c3c3000c0c303cc3f0c
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcffcfff0ffcf330fcf3f3cccc33f0cf0c20c0b30200cff33
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 18625555337
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f7f0c3033c0c0307f30f3c3c3000c0c303cc000c
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcffcff30ffc3f3cffc33fccc3023ff7ffd00cfcf3
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 18625555477
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd3ff40fdfcf00c133f7f30f3c3c3000c0c303cc3c3c
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ff3ffc3ff3ccc3f3cfc033f0cff02f008302f30bf33
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 18625555537
noncomputable def c373tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf00fc0f3000c0c30f0c3f30
noncomputable def c373tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc03043fcfcf0cfcf3f0ffc
noncomputable def c373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c373tll c373tlr
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3fffccc3f3cfff3300cfc33fff4cfdf3f4ffd0c0bcf3
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c373t⟩
theorem c373tll_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tll.values = true := by
  decide +kernel
theorem c373tlr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tlr.values = true := by
  decide +kernel
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c373tll c373tlr (by decide +kernel) c373tll_closed c373tlr_closed
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 21185555257
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3300cccc0330c0cc0c330f3303c0303330000c0f030cccc000cc
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cf4c33dc00f4c03d00cf400c1c03073ccc333303cccf0004003d
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199884) c374tll c374tlr
noncomputable def c374trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cf303300c0b030230c083cfdcf3f70cfdcc3f40cfd333f4f002
noncomputable def c374trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccfcf33fcc0fcf03f0ccfc30f3cc3cc3c33c30cccc33cf0cc303f
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199884) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trl.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trr.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 1985595237
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30c33c330ff0c33c303f0300300f300fcc00330000c300300ccc300f0
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30303c3f0200c083302030ccc3c133f04c0c10f33000c1033040cfd
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 3265595237
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3330cc0c3000cc03330c03c0f30fcc3c3000c0c300cc03f0
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf040fdc30730103043c1c007fcc00073ccf3303cc3f30301
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0333c08302cc0bf023008002c0083fd33f7cfdcff7c02
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf303fc0fcf3fff3003f3f3f0cc3f33fcf00f
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 4545595237
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c3030ccc3fc0c00c30c3300f0c33c03330000c300300fcc303f0
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0c0f03c083f02030cc0cfd00c08c3c100304c0c133f043302
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 5825595237
noncomputable def c378tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3ffa007354c02680191573f45000354cff3201ce6c3f48806cbb807e801cd5300048064b988d14000e6c28a5000050c000000006014a500001804d14000e6401cc80739b0
noncomputable def c378tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfc6801cd8a41fa0d97dc50000325f6968a50003629026801cd8a41f88d97a6cffe2365e9b3fff8e73a6c003e39ce9b01ff8e73a6c0012325e9b00000003201
noncomputable def c378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4336306799964) c378tll c378tlr
noncomputable def c378trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1fa0d8e8abffe8363a2ac00012fb483ffe239b1d480000c864830001363b89ff45006c72a001239b1d4bffe0e73de5003839cf7941fe0e73de500000190c081f88e6c752
noncomputable def c378trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ff39effcffffce7bff3fffecbee34c0004e7bff3003f39effcffffcd8ee47003ecbee34c00fcd8ee4707f839b32efffe0e6ccbb07ff363b91c1ffb2fb8d3
noncomputable def c378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3773222075) c378trl c378trr
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4396450151877) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xd97192e39cc0398e6c00d801900018000), (unpackWindows 16 3 5 0xfffe0ffc00ffffc07f80073ffa03f4fc6804d3ff883f1fd1545280048000), c378t⟩
theorem c378tll_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tll.values = true := by
  decide +kernel
theorem c378tlr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tlr.values = true := by
  decide +kernel
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4336306799964) c378tll c378tlr (by decide +kernel) c378tll_closed c378tlr_closed
theorem c378trl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378trl.values = true := by
  decide +kernel
theorem c378trr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378trr.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3773222075) c378trl c378trr (by decide +kernel) c378trl_closed c378trr_closed
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4396450151877) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 8385595237
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33030c30cc3fc30cf0c0fc0c00c0fcc03330c3cc30c30000c30030c0cc300f0
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0c0f0fc0803020cc080c3333f04ccc130f0400c10c3303ccc303040cfd
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 9665595237
noncomputable def c380tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cc303300ccc30c30000c300300c0c03c30
noncomputable def c380tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c30cc0c30c330ff0c03c30cf0c0fc0c00c
noncomputable def c380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c380tll c380tlr
noncomputable def c380trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f4c3c133f04c0c10f330000100304ccc1
noncomputable def c380trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c0c3300fcc3f020000803020cc080033
noncomputable def c380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c380trl c380trr
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c380t⟩
theorem c380tll_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tll.values = true := by
  decide +kernel
theorem c380tlr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tlr.values = true := by
  decide +kernel
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c380tll c380tlr (by decide +kernel) c380tll_closed c380tlr_closed
theorem c380trl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trl.values = true := by
  decide +kernel
theorem c380trr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trr.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c380trl c380trr (by decide +kernel) c380trl_closed c380trr_closed
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 10945595237
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cc303300ccc30c30000c300300c0c03c30
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c30cc0c30c330ff0c03c30cf0c0fc0c00c
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c381tll c381tlr
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c0c3300fcc3f0200c083302000cc0cfd33f0400fd333043ccc00304c0c130f040002
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 12225595237
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3300c0c33ff00fc0ff00030cf0fcc00f00cc003030c3c303cc3cf0
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdcf070c10f040fdff333cc3f33cccc330ccc0f300c1
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c382tll c382tlr
noncomputable def c382trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f0cf03330cc333fc0b3023c0bffdcff4ffd0c08033
noncomputable def c382trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcffc3f30f3c3c3cff03f00f303fff3cfccff3003c30f
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trl.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trr.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 14785595237
noncomputable def c383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330c0fc000cc030f30fcc3c3000c0c300cc00f0
noncomputable def c383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf07fcc03070c10f333ccc330cccf330fcc
noncomputable def c383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c383tll c383tlr
noncomputable def c383trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cff0200cf0330c0b302c3f4cfdf3f4f02
noncomputable def c383trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f0fff3ff00ff03fcfccff3ffccc3f
noncomputable def c383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c383trl c383trr
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tll_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tll.values = true := by
  decide +kernel
theorem c383tlr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tlr.values = true := by
  decide +kernel
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c383tll c383tlr (by decide +kernel) c383tll_closed c383tlr_closed
theorem c383trl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383trl.values = true := by
  decide +kernel
theorem c383trr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383trr.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c383trl c383trr (by decide +kernel) c383trl_closed c383trr_closed
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 17345595237
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c3030ccc3fc0c00c30c3300f0c33c03330000c300300fcc303f0
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3030fc33020fc080c3333f040cfd00304c0c130f040302
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 18625595237
noncomputable def c385tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc40101f6c00d34ce0025400310a6400024311951d0950a0000d3100000000000c00d349000003005cd2400000c00000900311918
noncomputable def c385tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x215cd000009030000000c4180800090d33905234d340000240c02540034ce295cd340003749615cd0000dd250000031197494001f0d34dd6d
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 232327665999141) c385tll c385tlr
noncomputable def c385trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x8570037613734d3400dd84dd734d003761378573400dd84dd785700000d0f00000465d240d734d00000d0f3615c0000343c00004ce41f27
noncomputable def c385trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x4d37617f5cd8400035dde15e10000d7770008434d35ddc08570034cd4f5e15c00dd84dc001f0d339b43857340003353cd3610000d777
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 237868177383735) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 205621507) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x31190d34c00d30d33800c40000c0000), (unpackWindows 14 3 6 0x85785736134d8400210007d78573615c08570095215cd5cd34d34d000240000), c385t⟩
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tll.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tlr.values = true := by
  decide +kernel
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 232327665999141) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trl.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trr.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 237868177383735) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 205621507) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 21185595237
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c30cc0c30c330ff0c33c303f03003000f0c3cc03f30c0cc00030c00c30c300ccc300f0
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f030cc03f303c0803020cc083f0233f0403c130f04c0c10f33000c1333040cfd
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 22465595237
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33030c30cc3fc30cf0c0fc0c00c0fcc03330c3cc30c30000c30030c0cc300f0
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0c3f0fc0803020cc080c3333f04ccc130f0400c10c3303ccc303040cfd
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 23745595237
noncomputable def c388tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8d1539ce6c39454e739b0e51401ce6c23450e739b0e51439ce6c0004eddbb9800137ceee600048064b980000000060134500039900012c76ee6234500739b0
noncomputable def c388tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe514edde6c234567779b08d15765e6c39455d979b08d14edde6c39456ef39b08d15365e6c394532f39b0e51579ce6c234532f39b08d15bbce6c39454d979b0
noncomputable def c388tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2423802771888) c388tlll c388tllr
noncomputable def c388tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x268019157291a0e6c55c0263bbb2ee28ae31dbbb8a2b9b76eee28a8de6cbb8a2b979b2ee28a8ce6cbb8a2a239b2ee28ae0e6cbb8a2b939b2ee0098b2ecbb8
noncomputable def c388tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2697ced5700048c97a645729bbb157009a31db55c0269b76d57291a32ec55c5728cbb157291a5e6c55ca46939b15715ca4e6c55c572979b157291a6eec55c
noncomputable def c388tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497348097372) c388tlrl c388tlrr
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3935640713648) c388tll c388tlr
noncomputable def c388trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeddf2940006777ca54d14cbe79b000000032010000325f294004e777a644d15363b9b28ae5d97a64a2b9365e991348dd97a640012edde9913453b6ee6c
noncomputable def c388trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d15365f314004dd97cc55728cbcd8a691a6ef36295729bbcd8a691a5e73629572979cd8a691a4e73629a46839cd8a55ca0e73629572939cd8a691a32f3629
noncomputable def c388trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41339532841) c388trll c388trlr
noncomputable def c388trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d2379b1d4a8ae5e6c752001239b1d49348ce6c752a2b939b1d480005f3b3020268cbb1ca800031db3024d14eddd9c400000643020001b76cc0809a6eec72a
noncomputable def c388trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13763a34d3454d8e8f30000cbe769c09a32f98ab0269363b71c0006ef94830001363b69c00067664830000321920c0003b6648300004be520c0003b6eda7
noncomputable def c388trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1260238674) c388trrl c388trrr
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1324273464945) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325212990052) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 25 3 5 0x5f3bdbb6c76d97ce77776ef765e6cb8c97dde6cbcef39ce731ce601cddb74d8eddd8cbb2f364e6c1cd801900018000), (unpackWindows 8 3 5 0xa2b8ae5291a01344d229a280048000), c388t⟩
theorem c388tlll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlll.values = true := by
  decide +kernel
theorem c388tllr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tllr.values = true := by
  decide +kernel
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2423802771888) c388tlll c388tllr (by decide +kernel) c388tlll_closed c388tllr_closed
theorem c388tlrl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlrl.values = true := by
  decide +kernel
theorem c388tlrr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlrr.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497348097372) c388tlrl c388tlrr (by decide +kernel) c388tlrl_closed c388tlrr_closed
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3935640713648) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trll.values = true := by
  decide +kernel
theorem c388trlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trlr.values = true := by
  decide +kernel
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41339532841) c388trll c388trlr (by decide +kernel) c388trll_closed c388trlr_closed
theorem c388trrl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trrl.values = true := by
  decide +kernel
theorem c388trrr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trrr.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1260238674) c388trrl c388trrr (by decide +kernel) c388trrl_closed c388trrr_closed
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1324273464945) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325212990052) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 8385595257
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d03070c10c04001c007301fc30c0cf030f3000c0c300030ccc
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f0fcccf3f3cc00ffc083023c08c0203f4002f008033
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 9665595257
noncomputable def c390tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc007f0c33300013033c0c00c0c303cc0f0c
noncomputable def c390tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d30f7c3d0cf403dcc040c1c30703d
noncomputable def c390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c390tll c390tlr
noncomputable def c390trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c08f02fc08c02fcf40fd000bc02
noncomputable def c390trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03c0cf333c00f33cfcf30fccc0f
noncomputable def c390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c390trl c390trr
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c390t⟩
theorem c390tll_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tll.values = true := by
  decide +kernel
theorem c390tlr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tlr.values = true := by
  decide +kernel
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c390tll c390tlr (by decide +kernel) c390tll_closed c390tlr_closed
theorem c390trl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390trl.values = true := by
  decide +kernel
theorem c390trr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390trr.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c390trl c390trr (by decide +kernel) c390trl_closed c390trr_closed
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 17345595257
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f733dcc040c1c307f0c3330f3000c0c30f033001
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff3cc3f300fff0200cc302300bc023c08cf3
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 21185595257
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330f0cfc300cc03c0c0c00c0c303cc3c0c
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc3043c1cf073013f33fccc0040c1
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0bc020c08f02c3f73fd0cf733d03f4c02
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30fc3f303cccf3f3ccff3
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 22465595257
noncomputable def c393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc007ccc3f33fccf033f0c00c0c303cc0ccc
noncomputable def c393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcf0703d03070c10f0733d
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c393tll c393tlr
noncomputable def c393trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccf02fc08033300bc02cff4ffdfff4302
noncomputable def c393trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fc3ff3ffc03f0fccff3ffccc3f
noncomputable def c393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c393trl c393trr
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tll.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tlr.values = true := by
  decide +kernel
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393trl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393trl.values = true := by
  decide +kernel
theorem c393trr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393trr.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c393trl c393trr (by decide +kernel) c393trl_closed c393trr_closed
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
