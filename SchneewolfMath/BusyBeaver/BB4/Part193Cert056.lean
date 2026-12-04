import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c6120M : Machine 4 := unpackMachine4 16651495597
noncomputable def c6120tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0fc030fccc3f303f0000c0303000fc0c3f0
noncomputable def c6120tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1ffff000f1c03c73ffc3cff3f3fc0fff0fffc
noncomputable def c6120tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c6120tlll c6120tllr
noncomputable def c6120tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32fffc400fdc03f73ff133fc7cff10ffc4fff1
noncomputable def c6120tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff2c3fc8cff2f3fcbc3f200fcb03f230fc80ff2
noncomputable def c6120tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c6120tlrl c6120tlrr
noncomputable def c6120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c6120tll c6120tlr
noncomputable def c6120trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ce0033b00ce3033b000e3ffcbfff200038c00e
noncomputable def c6120trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ce0cf3b33ce3cf38c3cecc33803cec0f3bc3ce
noncomputable def c6120trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c6120trll c6120trlr
noncomputable def c6120trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ff3ff3bffce00ffc3fcec3f38cfcef3f3b3fce
noncomputable def c6120trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff0ffff3fff3fffccffff0ffc0fffc3fffcfff
noncomputable def c6120trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50175) c6120trrl c6120trrr
noncomputable def c6120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c6120trl c6120trr
noncomputable def c6120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c6120tl c6120tr
noncomputable def c6120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c6120t⟩
theorem c6120tlll_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tlll.values = true := by
  decide +kernel
theorem c6120tllr_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tllr.values = true := by
  decide +kernel
theorem c6120tll_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c6120tlll c6120tllr (by decide +kernel) c6120tlll_closed c6120tllr_closed
theorem c6120tlrl_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tlrl.values = true := by
  decide +kernel
theorem c6120tlrr_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tlrr.values = true := by
  decide +kernel
theorem c6120tlr_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c6120tlrl c6120tlrr (by decide +kernel) c6120tlrl_closed c6120tlrr_closed
theorem c6120tl_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c6120tll c6120tlr (by decide +kernel) c6120tll_closed c6120tlr_closed
theorem c6120trll_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120trll.values = true := by
  decide +kernel
theorem c6120trlr_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120trlr.values = true := by
  decide +kernel
theorem c6120trl_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c6120trll c6120trlr (by decide +kernel) c6120trll_closed c6120trlr_closed
theorem c6120trrl_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120trrl.values = true := by
  decide +kernel
theorem c6120trrr_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120trrr.values = true := by
  decide +kernel
theorem c6120trr_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50175) c6120trrl c6120trrr (by decide +kernel) c6120trrl_closed c6120trrr_closed
theorem c6120tr_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c6120trl c6120trr (by decide +kernel) c6120trl_closed c6120trr_closed
theorem c6120t_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c6120tl c6120tr (by decide +kernel) c6120tl_closed c6120tr_closed
noncomputable def c6120 : VerifiedNonhalting4 := ⟨c6120M,
  GhostNGram.check_neverHalts c6120M c6120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6120t_closed)⟩
noncomputable def c6121M : Machine 4 := unpackMachine4 16654599597
noncomputable def c6121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ccdf334c32f3f00f100c3c3033f30f1
noncomputable def c6121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcce3fcbff2333b03f
noncomputable def c6121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6121tl c6121tr
noncomputable def c6121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6121t⟩
theorem c6121tl_closed : every (GhostNGram.checkLocal c6121M c6121S 1) c6121tl.values = true := by
  decide +kernel
theorem c6121tr_closed : every (GhostNGram.checkLocal c6121M c6121S 1) c6121tr.values = true := by
  decide +kernel
theorem c6121t_closed : every (GhostNGram.checkLocal c6121M c6121S 1) c6121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6121tl c6121tr (by decide +kernel) c6121tl_closed c6121tr_closed
noncomputable def c6121 : VerifiedNonhalting4 := ⟨c6121M,
  GhostNGram.check_neverHalts c6121M c6121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6121t_closed)⟩
noncomputable def c6122M : Machine 4 := unpackMachine4 16654663597
noncomputable def c6122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30cb0f1f0f4cfdf3f3c3100c3c3033f00f1
noncomputable def c6122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff333bccecfc8ff2ffcb03f
noncomputable def c6122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6122tl c6122tr
noncomputable def c6122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6122t⟩
theorem c6122tl_closed : every (GhostNGram.checkLocal c6122M c6122S 1) c6122tl.values = true := by
  decide +kernel
theorem c6122tr_closed : every (GhostNGram.checkLocal c6122M c6122S 1) c6122tr.values = true := by
  decide +kernel
theorem c6122t_closed : every (GhostNGram.checkLocal c6122M c6122S 1) c6122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6122tl c6122tr (by decide +kernel) c6122tl_closed c6122tr_closed
noncomputable def c6122 : VerifiedNonhalting4 := ⟨c6122M,
  GhostNGram.check_neverHalts c6122M c6122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6122t_closed)⟩
noncomputable def c6123M : Machine 4 := unpackMachine4 16654679597
noncomputable def c6123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc8cfdf3f4c32f3f00f100c3c3033f30f1
noncomputable def c6123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff33b03f3fcbff2333bc3f
noncomputable def c6123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6123tl c6123tr
noncomputable def c6123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6123t⟩
theorem c6123tl_closed : every (GhostNGram.checkLocal c6123M c6123S 1) c6123tl.values = true := by
  decide +kernel
theorem c6123tr_closed : every (GhostNGram.checkLocal c6123M c6123S 1) c6123tr.values = true := by
  decide +kernel
theorem c6123t_closed : every (GhostNGram.checkLocal c6123M c6123S 1) c6123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6123tl c6123tr (by decide +kernel) c6123tl_closed c6123tr_closed
noncomputable def c6123 : VerifiedNonhalting4 := ⟨c6123M,
  GhostNGram.check_neverHalts c6123M c6123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6123t_closed)⟩
noncomputable def c6124M : Machine 4 := unpackMachine4 16654719597
noncomputable def c6124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f4c32f3f00f100c3c3033f30f1
noncomputable def c6124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcce3fcbff2333b03f
noncomputable def c6124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6124tl c6124tr
noncomputable def c6124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6124t⟩
theorem c6124tl_closed : every (GhostNGram.checkLocal c6124M c6124S 1) c6124tl.values = true := by
  decide +kernel
theorem c6124tr_closed : every (GhostNGram.checkLocal c6124M c6124S 1) c6124tr.values = true := by
  decide +kernel
theorem c6124t_closed : every (GhostNGram.checkLocal c6124M c6124S 1) c6124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6124tl c6124tr (by decide +kernel) c6124tl_closed c6124tr_closed
noncomputable def c6124 : VerifiedNonhalting4 := ⟨c6124M,
  GhostNGram.check_neverHalts c6124M c6124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6124t_closed)⟩
noncomputable def c6125M : Machine 4 := unpackMachine4 16670623597
noncomputable def c6125tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfc3cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c6125tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8fcd3337ccdff3430d3c34c0d03c400df037f0d
noncomputable def c6125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c6125tll c6125tlr
noncomputable def c6125trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccef338f0e303bc0efc383f23fc8cf2fcc80f2f3cbff2
noncomputable def c6125trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc33f3cfcc3fff3803ff0fff3f
noncomputable def c6125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c6125trl c6125trr
noncomputable def c6125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c6125tl c6125tr
noncomputable def c6125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6125t⟩
theorem c6125tll_closed : every (GhostNGram.checkLocal c6125M c6125S 1) c6125tll.values = true := by
  decide +kernel
theorem c6125tlr_closed : every (GhostNGram.checkLocal c6125M c6125S 1) c6125tlr.values = true := by
  decide +kernel
theorem c6125tl_closed : every (GhostNGram.checkLocal c6125M c6125S 1) c6125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c6125tll c6125tlr (by decide +kernel) c6125tll_closed c6125tlr_closed
theorem c6125trl_closed : every (GhostNGram.checkLocal c6125M c6125S 1) c6125trl.values = true := by
  decide +kernel
theorem c6125trr_closed : every (GhostNGram.checkLocal c6125M c6125S 1) c6125trr.values = true := by
  decide +kernel
theorem c6125tr_closed : every (GhostNGram.checkLocal c6125M c6125S 1) c6125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c6125trl c6125trr (by decide +kernel) c6125trl_closed c6125trr_closed
theorem c6125t_closed : every (GhostNGram.checkLocal c6125M c6125S 1) c6125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c6125tl c6125tr (by decide +kernel) c6125tl_closed c6125tr_closed
noncomputable def c6125 : VerifiedNonhalting4 := ⟨c6125M,
  GhostNGram.check_neverHalts c6125M c6125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6125t_closed)⟩
noncomputable def c6126M : Machine 4 := unpackMachine4 16670639597
noncomputable def c6126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbccdf0c8cf233f00f100c3c30f0f0ccd
noncomputable def c6126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffff3f33ffcfff0fc33ff038cce30fcf3f
noncomputable def c6126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6126tl c6126tr
noncomputable def c6126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6126t⟩
theorem c6126tl_closed : every (GhostNGram.checkLocal c6126M c6126S 1) c6126tl.values = true := by
  decide +kernel
theorem c6126tr_closed : every (GhostNGram.checkLocal c6126M c6126S 1) c6126tr.values = true := by
  decide +kernel
theorem c6126t_closed : every (GhostNGram.checkLocal c6126M c6126S 1) c6126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6126tl c6126tr (by decide +kernel) c6126tl_closed c6126tr_closed
noncomputable def c6126 : VerifiedNonhalting4 := ⟨c6126M,
  GhostNGram.check_neverHalts c6126M c6126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6126t_closed)⟩
noncomputable def c6127M : Machine 4 := unpackMachine4 16670663597
noncomputable def c6127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf233f7cfdf0cbc3103c7c3c00c3c3033f3c3d
noncomputable def c6127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cff0ffcf3ffcfccff30ffc3ff038ccef33833f
noncomputable def c6127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6127tl c6127tr
noncomputable def c6127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6127t⟩
theorem c6127tl_closed : every (GhostNGram.checkLocal c6127M c6127S 1) c6127tl.values = true := by
  decide +kernel
theorem c6127tr_closed : every (GhostNGram.checkLocal c6127M c6127S 1) c6127tr.values = true := by
  decide +kernel
theorem c6127t_closed : every (GhostNGram.checkLocal c6127M c6127S 1) c6127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6127tl c6127tr (by decide +kernel) c6127tl_closed c6127tr_closed
noncomputable def c6127 : VerifiedNonhalting4 := ⟨c6127M,
  GhostNGram.check_neverHalts c6127M c6127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6127t_closed)⟩
noncomputable def c6128M : Machine 4 := unpackMachine4 16670695597
noncomputable def c6128tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fdfc3f7f3fc0cff0f3fc003c430fc3c3f0f03c000c3f030fc0f3f0fc
noncomputable def c6128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338f0cefcfc8f00efc03803f20cfc8f0f2fc0c830f2fc3c8f3f2
noncomputable def c6128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c6128tll c6128tlr
noncomputable def c6128trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f0ccfcf33ffccfcf03ffc0fff3ce0cf38f3ce0c0fc033f
noncomputable def c6128trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0ffffcfc30fffc3fcf3ff
noncomputable def c6128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65343) c6128trl c6128trr
noncomputable def c6128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c6128tl c6128tr
noncomputable def c6128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c6128t⟩
theorem c6128tll_closed : every (GhostNGram.checkLocal c6128M c6128S 2) c6128tll.values = true := by
  decide +kernel
theorem c6128tlr_closed : every (GhostNGram.checkLocal c6128M c6128S 2) c6128tlr.values = true := by
  decide +kernel
theorem c6128tl_closed : every (GhostNGram.checkLocal c6128M c6128S 2) c6128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c6128tll c6128tlr (by decide +kernel) c6128tll_closed c6128tlr_closed
theorem c6128trl_closed : every (GhostNGram.checkLocal c6128M c6128S 2) c6128trl.values = true := by
  decide +kernel
theorem c6128trr_closed : every (GhostNGram.checkLocal c6128M c6128S 2) c6128trr.values = true := by
  decide +kernel
theorem c6128tr_closed : every (GhostNGram.checkLocal c6128M c6128S 2) c6128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65343) c6128trl c6128trr (by decide +kernel) c6128trl_closed c6128trr_closed
theorem c6128t_closed : every (GhostNGram.checkLocal c6128M c6128S 2) c6128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c6128tl c6128tr (by decide +kernel) c6128tl_closed c6128tr_closed
noncomputable def c6128 : VerifiedNonhalting4 := ⟨c6128M,
  GhostNGram.check_neverHalts c6128M c6128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6128t_closed)⟩
noncomputable def c6129M : Machine 4 := unpackMachine4 16670703597
noncomputable def c6129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c3c30f0f3cfc
noncomputable def c6129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc3233c8ffd33f7cfd0ff7ffd
noncomputable def c6129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c6129tll c6129tlr
noncomputable def c6129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcfceff38cce3fcbff2f03bcce
noncomputable def c6129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0cfcf3ffcffcff
noncomputable def c6129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c6129trl c6129trr
noncomputable def c6129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6129tl c6129tr
noncomputable def c6129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6129t⟩
theorem c6129tll_closed : every (GhostNGram.checkLocal c6129M c6129S 1) c6129tll.values = true := by
  decide +kernel
theorem c6129tlr_closed : every (GhostNGram.checkLocal c6129M c6129S 1) c6129tlr.values = true := by
  decide +kernel
theorem c6129tl_closed : every (GhostNGram.checkLocal c6129M c6129S 1) c6129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c6129tll c6129tlr (by decide +kernel) c6129tll_closed c6129tlr_closed
theorem c6129trl_closed : every (GhostNGram.checkLocal c6129M c6129S 1) c6129trl.values = true := by
  decide +kernel
theorem c6129trr_closed : every (GhostNGram.checkLocal c6129M c6129S 1) c6129trr.values = true := by
  decide +kernel
theorem c6129tr_closed : every (GhostNGram.checkLocal c6129M c6129S 1) c6129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c6129trl c6129trr (by decide +kernel) c6129trl_closed c6129trr_closed
theorem c6129t_closed : every (GhostNGram.checkLocal c6129M c6129S 1) c6129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6129tl c6129tr (by decide +kernel) c6129tl_closed c6129tr_closed
noncomputable def c6129 : VerifiedNonhalting4 := ⟨c6129M,
  GhostNGram.check_neverHalts c6129M c6129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6129t_closed)⟩
noncomputable def c6130M : Machine 4 := unpackMachine4 16670711597
noncomputable def c6130tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fd3c0cbf0fc003c4f0fdfc0f030fc000c3f0303c0f0f0fc
noncomputable def c6130tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33bf3f23c03bf00e00fc833f20c3c8f0f2fc3c8f3f2
noncomputable def c6130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c6130tll c6130tlr
noncomputable def c6130trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff03f00cfc333ffcf38303ffc33833ce3cf38f03f
noncomputable def c6130trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc03ff0cffcf3ff0c3fcf0ff0fcfcff3fffcfff0ff
noncomputable def c6130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3903) c6130trl c6130trr
noncomputable def c6130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c6130tl c6130tr
noncomputable def c6130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c6130t⟩
theorem c6130tll_closed : every (GhostNGram.checkLocal c6130M c6130S 2) c6130tll.values = true := by
  decide +kernel
theorem c6130tlr_closed : every (GhostNGram.checkLocal c6130M c6130S 2) c6130tlr.values = true := by
  decide +kernel
theorem c6130tl_closed : every (GhostNGram.checkLocal c6130M c6130S 2) c6130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c6130tll c6130tlr (by decide +kernel) c6130tll_closed c6130tlr_closed
theorem c6130trl_closed : every (GhostNGram.checkLocal c6130M c6130S 2) c6130trl.values = true := by
  decide +kernel
theorem c6130trr_closed : every (GhostNGram.checkLocal c6130M c6130S 2) c6130trr.values = true := by
  decide +kernel
theorem c6130tr_closed : every (GhostNGram.checkLocal c6130M c6130S 2) c6130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3903) c6130trl c6130trr (by decide +kernel) c6130trl_closed c6130trr_closed
theorem c6130t_closed : every (GhostNGram.checkLocal c6130M c6130S 2) c6130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c6130tl c6130tr (by decide +kernel) c6130tl_closed c6130tr_closed
noncomputable def c6130 : VerifiedNonhalting4 := ⟨c6130M,
  GhostNGram.check_neverHalts c6130M c6130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6130t_closed)⟩
noncomputable def c6131M : Machine 4 := unpackMachine4 16670719597
noncomputable def c6131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbc0ef0c8cf2f3c80f133f7c3c00c3c3033f3cfd
noncomputable def c6131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0cfcf3ff338c3ff0fff3f
noncomputable def c6131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c6131tl c6131tr
noncomputable def c6131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6131t⟩
theorem c6131tl_closed : every (GhostNGram.checkLocal c6131M c6131S 1) c6131tl.values = true := by
  decide +kernel
theorem c6131tr_closed : every (GhostNGram.checkLocal c6131M c6131S 1) c6131tr.values = true := by
  decide +kernel
theorem c6131t_closed : every (GhostNGram.checkLocal c6131M c6131S 1) c6131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c6131tl c6131tr (by decide +kernel) c6131tl_closed c6131tr_closed
noncomputable def c6131 : VerifiedNonhalting4 := ⟨c6131M,
  GhostNGram.check_neverHalts c6131M c6131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6131t_closed)⟩
noncomputable def c6132M : Machine 4 := unpackMachine4 16677039597
noncomputable def c6132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23337ccd33c8cfc00c3c30f0f00f1
noncomputable def c6132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfff3fcf3ff0f8cfe0cfff3f
noncomputable def c6132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6132tl c6132tr
noncomputable def c6132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6132t⟩
theorem c6132tl_closed : every (GhostNGram.checkLocal c6132M c6132S 1) c6132tl.values = true := by
  decide +kernel
theorem c6132tr_closed : every (GhostNGram.checkLocal c6132M c6132S 1) c6132tr.values = true := by
  decide +kernel
theorem c6132t_closed : every (GhostNGram.checkLocal c6132M c6132S 1) c6132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6132tl c6132tr (by decide +kernel) c6132tl_closed c6132tr_closed
noncomputable def c6132 : VerifiedNonhalting4 := ⟨c6132M,
  GhostNGram.check_neverHalts c6132M c6132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6132t_closed)⟩
noncomputable def c6133M : Machine 4 := unpackMachine4 16677095597
noncomputable def c6133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0f803f23c0f8f0fdfcff000f1fc3f433fc3c3f3f0fcfc0f00030fc0c0f03c0c3f0f3fc
noncomputable def c6133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3ff0cffcf3ff03ffff0ff0c3fcf0ff3cff8f0fefc3f833fefcff803ff
noncomputable def c6133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c6133tl c6133tr
noncomputable def c6133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c6133t⟩
theorem c6133tl_closed : every (GhostNGram.checkLocal c6133M c6133S 2) c6133tl.values = true := by
  decide +kernel
theorem c6133tr_closed : every (GhostNGram.checkLocal c6133M c6133S 2) c6133tr.values = true := by
  decide +kernel
theorem c6133t_closed : every (GhostNGram.checkLocal c6133M c6133S 2) c6133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c6133tl c6133tr (by decide +kernel) c6133tl_closed c6133tr_closed
noncomputable def c6133 : VerifiedNonhalting4 := ⟨c6133M,
  GhostNGram.check_neverHalts c6133M c6133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6133t_closed)⟩
noncomputable def c6134M : Machine 4 := unpackMachine4 16677119597
noncomputable def c6134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33fbcfef3fc3f233f7cfd33f0030f0c3c3c03c7c3e
noncomputable def c6134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6134t⟩
theorem c6134t_closed : every (GhostNGram.checkLocal c6134M c6134S 1) c6134t.values = true := by
  decide +kernel
noncomputable def c6134 : VerifiedNonhalting4 := ⟨c6134M,
  GhostNGram.check_neverHalts c6134M c6134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6134t_closed)⟩
noncomputable def c6135M : Machine 4 := unpackMachine4 16680215597
noncomputable def c6135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3f230f8cfef0c40f100c0c3c33f3c0d
noncomputable def c6135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c6135t⟩
theorem c6135t_closed : every (GhostNGram.checkLocal c6135M c6135S 1) c6135t.values = true := by
  decide +kernel
noncomputable def c6135 : VerifiedNonhalting4 := ⟨c6135M,
  GhostNGram.check_neverHalts c6135M c6135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6135t_closed)⟩
noncomputable def c6136M : Machine 4 := unpackMachine4 16680239597
noncomputable def c6136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf23337ccdf0cbc3103c7c3c00c3c3033f3c0d
noncomputable def c6136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cff0ffcf3ffcfccff30ffc3ff0f8cfef3f833f
noncomputable def c6136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6136tl c6136tr
noncomputable def c6136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6136t⟩
theorem c6136tl_closed : every (GhostNGram.checkLocal c6136M c6136S 1) c6136tl.values = true := by
  decide +kernel
theorem c6136tr_closed : every (GhostNGram.checkLocal c6136M c6136S 1) c6136tr.values = true := by
  decide +kernel
theorem c6136t_closed : every (GhostNGram.checkLocal c6136M c6136S 1) c6136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6136tl c6136tr (by decide +kernel) c6136tl_closed c6136tr_closed
noncomputable def c6136 : VerifiedNonhalting4 := ⟨c6136M,
  GhostNGram.check_neverHalts c6136M c6136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6136t_closed)⟩
noncomputable def c6137M : Machine 4 := unpackMachine4 16680295597
noncomputable def c6137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c403033f3c3d
noncomputable def c6137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c6137t⟩
theorem c6137t_closed : every (GhostNGram.checkLocal c6137M c6137S 1) c6137t.values = true := by
  decide +kernel
noncomputable def c6137 : VerifiedNonhalting4 := ⟨c6137M,
  GhostNGram.check_neverHalts c6137M c6137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6137t_closed)⟩
noncomputable def c6138M : Machine 4 := unpackMachine4 16683415597
noncomputable def c6138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f2fc3cbf0cd003c4f0cdfc0c8f33cfccf3f03c000c3f0300ccf030fc
noncomputable def c6138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcff00ffc3cfffc3fc0cff3f3fff33e0c3f8333e3c0fbf03e3ccf8f0ff
noncomputable def c6138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c6138tl c6138tr
noncomputable def c6138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c6138t⟩
theorem c6138tl_closed : every (GhostNGram.checkLocal c6138M c6138S 2) c6138tl.values = true := by
  decide +kernel
theorem c6138tr_closed : every (GhostNGram.checkLocal c6138M c6138S 2) c6138tr.values = true := by
  decide +kernel
theorem c6138t_closed : every (GhostNGram.checkLocal c6138M c6138S 2) c6138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c6138tl c6138tr (by decide +kernel) c6138tl_closed c6138tr_closed
noncomputable def c6138 : VerifiedNonhalting4 := ⟨c6138M,
  GhostNGram.check_neverHalts c6138M c6138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6138t_closed)⟩
noncomputable def c6139M : Machine 4 := unpackMachine4 16683439597
noncomputable def c6139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccdf0c8cfc00c3c30f0f00f1
noncomputable def c6139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffcfccfff3fc33f0fcbc3e33f8f3f
noncomputable def c6139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c6139tl c6139tr
noncomputable def c6139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6139t⟩
theorem c6139tl_closed : every (GhostNGram.checkLocal c6139M c6139S 1) c6139tl.values = true := by
  decide +kernel
theorem c6139tr_closed : every (GhostNGram.checkLocal c6139M c6139S 1) c6139tr.values = true := by
  decide +kernel
theorem c6139t_closed : every (GhostNGram.checkLocal c6139M c6139S 1) c6139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c6139tl c6139tr (by decide +kernel) c6139tl_closed c6139tr_closed
noncomputable def c6139 : VerifiedNonhalting4 := ⟨c6139M,
  GhostNGram.check_neverHalts c6139M c6139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6139t_closed)⟩
noncomputable def c6140M : Machine 4 := unpackMachine4 16683495597
noncomputable def c6140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc8f03e3c3f7f0fdfc0c8f3fcfcff030fc000c3f0300cff000f1
noncomputable def c6140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffc03ff03ffc3fff0cff8f3fe0c3f8f0fefc3fbf3fe
noncomputable def c6140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c6140tl c6140tr
noncomputable def c6140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c6140t⟩
theorem c6140tl_closed : every (GhostNGram.checkLocal c6140M c6140S 2) c6140tl.values = true := by
  decide +kernel
theorem c6140tr_closed : every (GhostNGram.checkLocal c6140M c6140S 2) c6140tr.values = true := by
  decide +kernel
theorem c6140t_closed : every (GhostNGram.checkLocal c6140M c6140S 2) c6140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c6140tl c6140tr (by decide +kernel) c6140tl_closed c6140tr_closed
noncomputable def c6140 : VerifiedNonhalting4 := ⟨c6140M,
  GhostNGram.check_neverHalts c6140M c6140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6140t_closed)⟩
noncomputable def c6141M : Machine 4 := unpackMachine4 16683519597
noncomputable def c6141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3e33f83fff0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c6141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6141t⟩
theorem c6141t_closed : every (GhostNGram.checkLocal c6141M c6141S 1) c6141t.values = true := by
  decide +kernel
noncomputable def c6141 : VerifiedNonhalting4 := ⟨c6141M,
  GhostNGram.check_neverHalts c6141M c6141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6141t_closed)⟩
noncomputable def c6142M : Machine 4 := unpackMachine4 16686599597
noncomputable def c6142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc8ccdf334c32f3f00f100c3c3033f30f1
noncomputable def c6142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff3fb03f3fcbff233fbc3f
noncomputable def c6142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6142tl c6142tr
noncomputable def c6142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6142t⟩
theorem c6142tl_closed : every (GhostNGram.checkLocal c6142M c6142S 1) c6142tl.values = true := by
  decide +kernel
theorem c6142tr_closed : every (GhostNGram.checkLocal c6142M c6142S 1) c6142tr.values = true := by
  decide +kernel
theorem c6142t_closed : every (GhostNGram.checkLocal c6142M c6142S 1) c6142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6142tl c6142tr (by decide +kernel) c6142tl_closed c6142tr_closed
noncomputable def c6142 : VerifiedNonhalting4 := ⟨c6142M,
  GhostNGram.check_neverHalts c6142M c6142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6142t_closed)⟩
noncomputable def c6143M : Machine 4 := unpackMachine4 16686663597
noncomputable def c6143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fc3ff33fbc320fcbcfe33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c6143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6143t⟩
theorem c6143t_closed : every (GhostNGram.checkLocal c6143M c6143S 1) c6143t.values = true := by
  decide +kernel
noncomputable def c6143 : VerifiedNonhalting4 := ⟨c6143M,
  GhostNGram.check_neverHalts c6143M c6143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6143t_closed)⟩
noncomputable def c6144M : Machine 4 := unpackMachine4 16686679597
noncomputable def c6144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f0fffc320fc8cfe03c4cfd00c3c3033f3cfd
noncomputable def c6144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6144t⟩
theorem c6144t_closed : every (GhostNGram.checkLocal c6144M c6144S 1) c6144t.values = true := by
  decide +kernel
noncomputable def c6144 : VerifiedNonhalting4 := ⟨c6144M,
  GhostNGram.check_neverHalts c6144M c6144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6144t_closed)⟩
noncomputable def c6145M : Machine 4 := unpackMachine4 16686703597
noncomputable def c6145tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c5e01cf295f178073ca5aad2000e6762f4800399d055601cf294003e6f96940000000ca05e938000180000000006016938000180000e000da5000066f9281
noncomputable def c6145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1717df37cc57c5f7cdf315717cf37cc57c5f3cdf314155df37cc5aae39be6ef62f8e6f9bbd002b9be6eb6ab88e79bbd8be239e6ef4155cf37cc5
noncomputable def c6145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2833750957) c6145tll c6145tlr
noncomputable def c6145trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaae39be5f7a2f8e6f97de8be2000df3aab88e797de8be239e5f780005f25382002a000d6da2f4800038200017cdf356ab4800038200000194e0800ae6f95b6
noncomputable def c6145trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1717df378e77c5f7cde39d717cf378e77c5f3cde39c155df378e75c5e01ce39df1780738e77c5e000123c000006da9f00017cb6a7c155cf378e7
noncomputable def c6145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91670709391) c6145trl c6145trr
noncomputable def c6145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83066069) c6145tl c6145tr
noncomputable def c6145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be473cdf379e6e01cc0018000), (unpackWindows 9 3 5 0x158be355c5f17ae2f055717a6ab48000), c6145t⟩
theorem c6145tll_closed : every (GhostNGram.checkLocal c6145M c6145S 2) c6145tll.values = true := by
  decide +kernel
theorem c6145tlr_closed : every (GhostNGram.checkLocal c6145M c6145S 2) c6145tlr.values = true := by
  decide +kernel
theorem c6145tl_closed : every (GhostNGram.checkLocal c6145M c6145S 2) c6145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2833750957) c6145tll c6145tlr (by decide +kernel) c6145tll_closed c6145tlr_closed
theorem c6145trl_closed : every (GhostNGram.checkLocal c6145M c6145S 2) c6145trl.values = true := by
  decide +kernel
theorem c6145trr_closed : every (GhostNGram.checkLocal c6145M c6145S 2) c6145trr.values = true := by
  decide +kernel
theorem c6145tr_closed : every (GhostNGram.checkLocal c6145M c6145S 2) c6145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91670709391) c6145trl c6145trr (by decide +kernel) c6145trl_closed c6145trr_closed
theorem c6145t_closed : every (GhostNGram.checkLocal c6145M c6145S 2) c6145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83066069) c6145tl c6145tr (by decide +kernel) c6145tl_closed c6145tr_closed
noncomputable def c6145 : VerifiedNonhalting4 := ⟨c6145M,
  GhostNGram.check_neverHalts c6145M c6145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6145t_closed)⟩
noncomputable def c6146M : Machine 4 := unpackMachine4 16686719597
noncomputable def c6146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccfef3f83fff0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c6146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6146t⟩
theorem c6146t_closed : every (GhostNGram.checkLocal c6146M c6146S 1) c6146t.values = true := by
  decide +kernel
noncomputable def c6146 : VerifiedNonhalting4 := ⟨c6146M,
  GhostNGram.check_neverHalts c6146M c6146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6146t_closed)⟩
noncomputable def c6147M : Machine 4 := unpackMachine4 16948967597
noncomputable def c6147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfe0f0cffc03c4cfc00c00fc0ff03f2
noncomputable def c6147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6147t⟩
theorem c6147t_closed : every (GhostNGram.checkLocal c6147M c6147S 1) c6147t.values = true := by
  decide +kernel
noncomputable def c6147 : VerifiedNonhalting4 := ⟨c6147M,
  GhostNGram.check_neverHalts c6147M c6147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6147t_closed)⟩
noncomputable def c6148M : Machine 4 := unpackMachine4 17588967597
noncomputable def c6148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffffbcfe3ff83f3f0f80f10fc83fc00c0cfc3ff0cfe
noncomputable def c6148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6148t⟩
theorem c6148t_closed : every (GhostNGram.checkLocal c6148M c6148S 1) c6148t.values = true := by
  decide +kernel
noncomputable def c6148 : VerifiedNonhalting4 := ⟨c6148M,
  GhostNGram.check_neverHalts c6148M c6148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6148t_closed)⟩
noncomputable def c6149M : Machine 4 := unpackMachine4 18004967597
noncomputable def c6149tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033cccc30f000c30300cc33f0
noncomputable def c6149tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4cf1f3c4ff1cff0ffcfcf30fc33f00f1
noncomputable def c6149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c6149tll c6149tlr
noncomputable def c6149trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3f00ff030f38fceff380c3
noncomputable def c6149trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c6149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c6149trl c6149trr
noncomputable def c6149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6149tl c6149tr
noncomputable def c6149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6149t⟩
theorem c6149tll_closed : every (GhostNGram.checkLocal c6149M c6149S 1) c6149tll.values = true := by
  decide +kernel
theorem c6149tlr_closed : every (GhostNGram.checkLocal c6149M c6149S 1) c6149tlr.values = true := by
  decide +kernel
theorem c6149tl_closed : every (GhostNGram.checkLocal c6149M c6149S 1) c6149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c6149tll c6149tlr (by decide +kernel) c6149tll_closed c6149tlr_closed
theorem c6149trl_closed : every (GhostNGram.checkLocal c6149M c6149S 1) c6149trl.values = true := by
  decide +kernel
theorem c6149trr_closed : every (GhostNGram.checkLocal c6149M c6149S 1) c6149trr.values = true := by
  decide +kernel
theorem c6149tr_closed : every (GhostNGram.checkLocal c6149M c6149S 1) c6149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c6149trl c6149trr (by decide +kernel) c6149trl_closed c6149trr_closed
theorem c6149t_closed : every (GhostNGram.checkLocal c6149M c6149S 1) c6149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6149tl c6149tr (by decide +kernel) c6149tl_closed c6149tr_closed
noncomputable def c6149 : VerifiedNonhalting4 := ⟨c6149M,
  GhostNGram.check_neverHalts c6149M c6149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6149t_closed)⟩
noncomputable def c6150M : Machine 4 := unpackMachine4 18036967597
noncomputable def c6150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f1fff00f133c4cfc0ff03f000c303003f0ffc
noncomputable def c6150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff00c3c30ff8ffefffbc3f
noncomputable def c6150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6150tl c6150tr
noncomputable def c6150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6150t⟩
theorem c6150tl_closed : every (GhostNGram.checkLocal c6150M c6150S 1) c6150tl.values = true := by
  decide +kernel
theorem c6150tr_closed : every (GhostNGram.checkLocal c6150M c6150S 1) c6150tr.values = true := by
  decide +kernel
theorem c6150t_closed : every (GhostNGram.checkLocal c6150M c6150S 1) c6150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6150tl c6150tr (by decide +kernel) c6150tl_closed c6150tr_closed
noncomputable def c6150 : VerifiedNonhalting4 := ⟨c6150M,
  GhostNGram.check_neverHalts c6150M c6150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6150t_closed)⟩
noncomputable def c6151M : Machine 4 := unpackMachine4 18049767597
noncomputable def c6151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0fffc3f0fcbc0333fc0f133c8cfc00c3c3cc0c7cf2
noncomputable def c6151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6151t⟩
theorem c6151t_closed : every (GhostNGram.checkLocal c6151M c6151S 1) c6151t.values = true := by
  decide +kernel
noncomputable def c6151 : VerifiedNonhalting4 := ⟨c6151M,
  GhostNGram.check_neverHalts c6151M c6151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6151t_closed)⟩
noncomputable def c6152M : Machine 4 := unpackMachine4 18113783597
noncomputable def c6152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2c33400d033703203c7cfc00c4c3c00c0c3033f30f1
noncomputable def c6152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0ffff2cfc8ff2f00f0ff
noncomputable def c6152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6152tl c6152tr
noncomputable def c6152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6152t⟩
theorem c6152tl_closed : every (GhostNGram.checkLocal c6152M c6152S 1) c6152tl.values = true := by
  decide +kernel
theorem c6152tr_closed : every (GhostNGram.checkLocal c6152M c6152S 1) c6152tr.values = true := by
  decide +kernel
theorem c6152t_closed : every (GhostNGram.checkLocal c6152M c6152S 1) c6152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6152tl c6152tr (by decide +kernel) c6152tl_closed c6152tr_closed
noncomputable def c6152 : VerifiedNonhalting4 := ⟨c6152M,
  GhostNGram.check_neverHalts c6152M c6152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6152t_closed)⟩
noncomputable def c6153M : Machine 4 := unpackMachine4 18113799597
noncomputable def c6153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80cdc337032f3f00f100c0c3033f30f1
noncomputable def c6153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff00ffc3fffc8c03f00ccff
noncomputable def c6153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c6153tl c6153tr
noncomputable def c6153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6153t⟩
theorem c6153tl_closed : every (GhostNGram.checkLocal c6153M c6153S 1) c6153tl.values = true := by
  decide +kernel
theorem c6153tr_closed : every (GhostNGram.checkLocal c6153M c6153S 1) c6153tr.values = true := by
  decide +kernel
theorem c6153t_closed : every (GhostNGram.checkLocal c6153M c6153S 1) c6153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c6153tl c6153tr (by decide +kernel) c6153tl_closed c6153tr_closed
noncomputable def c6153 : VerifiedNonhalting4 := ⟨c6153M,
  GhostNGram.check_neverHalts c6153M c6153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6153t_closed)⟩
noncomputable def c6154M : Machine 4 := unpackMachine4 18113839597
noncomputable def c6154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f203cb0cdc0cb0f2c3c7cfc03c4c3c00c0c3033f00cd
noncomputable def c6154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0fff0330ff303f00c3033c0c0ff
noncomputable def c6154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c6154tl c6154tr
noncomputable def c6154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6154t⟩
theorem c6154tl_closed : every (GhostNGram.checkLocal c6154M c6154S 1) c6154tl.values = true := by
  decide +kernel
theorem c6154tr_closed : every (GhostNGram.checkLocal c6154M c6154S 1) c6154tr.values = true := by
  decide +kernel
theorem c6154t_closed : every (GhostNGram.checkLocal c6154M c6154S 1) c6154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c6154tl c6154tr (by decide +kernel) c6154tl_closed c6154tr_closed
noncomputable def c6154 : VerifiedNonhalting4 := ⟨c6154M,
  GhostNGram.check_neverHalts c6154M c6154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6154t_closed)⟩
noncomputable def c6155M : Machine 4 := unpackMachine4 18113855597
noncomputable def c6155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f203f70fdc0cbcfc03c4c3c00c0c3033f30f1
noncomputable def c6155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3fffcbc03f0fccff
noncomputable def c6155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c6155tl c6155tr
noncomputable def c6155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6155t⟩
theorem c6155tl_closed : every (GhostNGram.checkLocal c6155M c6155S 1) c6155tl.values = true := by
  decide +kernel
theorem c6155tr_closed : every (GhostNGram.checkLocal c6155M c6155S 1) c6155tr.values = true := by
  decide +kernel
theorem c6155t_closed : every (GhostNGram.checkLocal c6155M c6155S 1) c6155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c6155tl c6155tr (by decide +kernel) c6155tl_closed c6155tr_closed
noncomputable def c6155 : VerifiedNonhalting4 := ⟨c6155M,
  GhostNGram.check_neverHalts c6155M c6155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6155t_closed)⟩
noncomputable def c6156M : Machine 4 := unpackMachine4 18113879597
noncomputable def c6156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80fdc3f7032f3f00f100c0c3033f30f1
noncomputable def c6156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccffffcbc0330ffcff
noncomputable def c6156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c6156tl c6156tr
noncomputable def c6156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6156t⟩
theorem c6156tl_closed : every (GhostNGram.checkLocal c6156M c6156S 1) c6156tl.values = true := by
  decide +kernel
theorem c6156tr_closed : every (GhostNGram.checkLocal c6156M c6156S 1) c6156tr.values = true := by
  decide +kernel
theorem c6156t_closed : every (GhostNGram.checkLocal c6156M c6156S 1) c6156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c6156tl c6156tr (by decide +kernel) c6156tl_closed c6156tr_closed
noncomputable def c6156 : VerifiedNonhalting4 := ⟨c6156M,
  GhostNGram.check_neverHalts c6156M c6156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6156t_closed)⟩
noncomputable def c6157M : Machine 4 := unpackMachine4 18113895597
noncomputable def c6157tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d6cefbcc48f5b3bef31000acefbcb45c573bef311b15cefbcc4ab5601cee817158073ba0000000006016838000180000e000de51b158073ba0
noncomputable def c6157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ad580004035c56000100dab400003828ad00000e080000065382055a39df6b62b88e77dad0000000ca05ab4000399d8ad0000e677ad88e77dad
noncomputable def c6157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112111353028) c6157tll c6157tlr
noncomputable def c6157trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3bdedf79eb7002a000dafdb1edf79eb7077b7de7ade3dedf79eb7eb637de7abc00edf79eb78ae2000163c000006fa9f8ae37de7abd71edf79eb7
noncomputable def c6157trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23d68e778efef5a39de3be3decefb6e7ef7b3bedb9c1d68e778ef5c7b3bedb9db1ecefb6e700017de7b5fad880735df003b3bedb9c1decefb6e7
noncomputable def c6157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861197248719) c6157trl c6157trr
noncomputable def c6157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91939145103) c6157tl c6157tr
noncomputable def c6157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4efb1cee01cc0018000), (unpackWindows 19 3 5 0x1def63de83bd6c7ab8f400e8015eb6315c7bd6c7ad075a0ab5b15ae2bab5715a1ab40000), c6157t⟩
theorem c6157tll_closed : every (GhostNGram.checkLocal c6157M c6157S 2) c6157tll.values = true := by
  decide +kernel
theorem c6157tlr_closed : every (GhostNGram.checkLocal c6157M c6157S 2) c6157tlr.values = true := by
  decide +kernel
theorem c6157tl_closed : every (GhostNGram.checkLocal c6157M c6157S 2) c6157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112111353028) c6157tll c6157tlr (by decide +kernel) c6157tll_closed c6157tlr_closed
theorem c6157trl_closed : every (GhostNGram.checkLocal c6157M c6157S 2) c6157trl.values = true := by
  decide +kernel
theorem c6157trr_closed : every (GhostNGram.checkLocal c6157M c6157S 2) c6157trr.values = true := by
  decide +kernel
theorem c6157tr_closed : every (GhostNGram.checkLocal c6157M c6157S 2) c6157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861197248719) c6157trl c6157trr (by decide +kernel) c6157trl_closed c6157trr_closed
theorem c6157t_closed : every (GhostNGram.checkLocal c6157M c6157S 2) c6157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91939145103) c6157tl c6157tr (by decide +kernel) c6157tl_closed c6157tr_closed
noncomputable def c6157 : VerifiedNonhalting4 := ⟨c6157M,
  GhostNGram.check_neverHalts c6157M c6157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6157t_closed)⟩
noncomputable def c6158M : Machine 4 := unpackMachine4 18113911597
noncomputable def c6158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80fdc3f7032f3f00f100c0c3033f30f1
noncomputable def c6158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccff3fcbff2f00fcff
noncomputable def c6158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6158tl c6158tr
noncomputable def c6158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6158t⟩
theorem c6158tl_closed : every (GhostNGram.checkLocal c6158M c6158S 1) c6158tl.values = true := by
  decide +kernel
theorem c6158tr_closed : every (GhostNGram.checkLocal c6158M c6158S 1) c6158tr.values = true := by
  decide +kernel
theorem c6158t_closed : every (GhostNGram.checkLocal c6158M c6158S 1) c6158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6158tl c6158tr (by decide +kernel) c6158tl_closed c6158tr_closed
noncomputable def c6158 : VerifiedNonhalting4 := ⟨c6158M,
  GhostNGram.check_neverHalts c6158M c6158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6158t_closed)⟩
noncomputable def c6159M : Machine 4 := unpackMachine4 18305767597
noncomputable def c6159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0ffc0ff30ffc3f33fc0f10fcbc3c00c0c3c33f3c03
noncomputable def c6159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6159t⟩
theorem c6159t_closed : every (GhostNGram.checkLocal c6159M c6159S 1) c6159t.values = true := by
  decide +kernel
noncomputable def c6159 : VerifiedNonhalting4 := ⟨c6159M,
  GhostNGram.check_neverHalts c6159M c6159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6159t_closed)⟩
noncomputable def c6160M : Machine 4 := unpackMachine4 18369815597
noncomputable def c6160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0d03cbc0d03c4c0d3c34f3c33f0c3c00c003cf0f0331
noncomputable def c6160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fc3fffcfc0ff33fcc3ff0fc0c3f00ff03f30cf3f
noncomputable def c6160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6160tl c6160tr
noncomputable def c6160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c6160t⟩
theorem c6160tl_closed : every (GhostNGram.checkLocal c6160M c6160S 1) c6160tl.values = true := by
  decide +kernel
theorem c6160tr_closed : every (GhostNGram.checkLocal c6160M c6160S 1) c6160tr.values = true := by
  decide +kernel
theorem c6160t_closed : every (GhostNGram.checkLocal c6160M c6160S 1) c6160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6160tl c6160tr (by decide +kernel) c6160tl_closed c6160tr_closed
noncomputable def c6160 : VerifiedNonhalting4 := ⟨c6160M,
  GhostNGram.check_neverHalts c6160M c6160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6160t_closed)⟩
noncomputable def c6161M : Machine 4 := unpackMachine4 18369823597
noncomputable def c6161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc0ff33fcc3f0fcbc03f0ffc0d0034c0d00c403030f0cfc03c40f2
noncomputable def c6161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6161t⟩
theorem c6161t_closed : every (GhostNGram.checkLocal c6161M c6161S 1) c6161t.values = true := by
  decide +kernel
noncomputable def c6161 : VerifiedNonhalting4 := ⟨c6161M,
  GhostNGram.check_neverHalts c6161M c6161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6161t_closed)⟩
noncomputable def c6162M : Machine 4 := unpackMachine4 18369839597
noncomputable def c6162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20034c0df03403100c0c3c33f00f1
noncomputable def c6162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fc0ff33fc03f000cc03f00cc3f
noncomputable def c6162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6162tl c6162tr
noncomputable def c6162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6162t⟩
theorem c6162tl_closed : every (GhostNGram.checkLocal c6162M c6162S 1) c6162tl.values = true := by
  decide +kernel
theorem c6162tr_closed : every (GhostNGram.checkLocal c6162M c6162S 1) c6162tr.values = true := by
  decide +kernel
theorem c6162t_closed : every (GhostNGram.checkLocal c6162M c6162S 1) c6162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6162tl c6162tr (by decide +kernel) c6162tl_closed c6162tr_closed
noncomputable def c6162 : VerifiedNonhalting4 := ⟨c6162M,
  GhostNGram.check_neverHalts c6162M c6162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6162t_closed)⟩
noncomputable def c6163M : Machine 4 := unpackMachine4 18369895597
noncomputable def c6163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2fcf40f2f0f40f130f4f3d3ff0cfcf3f0f3c00c0c3c03f0331
noncomputable def c6163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0fc3c3fc0fcc3ff0ff3f
noncomputable def c6163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c6163tl c6163tr
noncomputable def c6163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6163t⟩
theorem c6163tl_closed : every (GhostNGram.checkLocal c6163M c6163S 1) c6163tl.values = true := by
  decide +kernel
theorem c6163tr_closed : every (GhostNGram.checkLocal c6163M c6163S 1) c6163tr.values = true := by
  decide +kernel
theorem c6163t_closed : every (GhostNGram.checkLocal c6163M c6163S 1) c6163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c6163tl c6163tr (by decide +kernel) c6163tl_closed c6163tr_closed
noncomputable def c6163 : VerifiedNonhalting4 := ⟨c6163M,
  GhostNGram.check_neverHalts c6163M c6163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6163t_closed)⟩
noncomputable def c6164M : Machine 4 := unpackMachine4 18369903597
noncomputable def c6164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfd03c43f100c0cfc3ff0c3d
noncomputable def c6164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff00fc3f3ff7ffd0fc8cff
noncomputable def c6164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c6164tl c6164tr
noncomputable def c6164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6164t⟩
theorem c6164tl_closed : every (GhostNGram.checkLocal c6164M c6164S 1) c6164tl.values = true := by
  decide +kernel
theorem c6164tr_closed : every (GhostNGram.checkLocal c6164M c6164S 1) c6164tr.values = true := by
  decide +kernel
theorem c6164t_closed : every (GhostNGram.checkLocal c6164M c6164S 1) c6164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c6164tl c6164tr (by decide +kernel) c6164tl_closed c6164tr_closed
noncomputable def c6164 : VerifiedNonhalting4 := ⟨c6164M,
  GhostNGram.check_neverHalts c6164M c6164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6164t_closed)⟩
noncomputable def c6165M : Machine 4 := unpackMachine4 18369919597
noncomputable def c6165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0ffc0ff30ffc3f33ffc3d0fc80f100c0cfc30f7c03
noncomputable def c6165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6165t⟩
theorem c6165t_closed : every (GhostNGram.checkLocal c6165M c6165S 1) c6165t.values = true := by
  decide +kernel
noncomputable def c6165 : VerifiedNonhalting4 := ⟨c6165M,
  GhostNGram.check_neverHalts c6165M c6165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6165t_closed)⟩
noncomputable def c6166M : Machine 4 := unpackMachine4 18436967597
noncomputable def c6166tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x30fbbef416dc3eefbd05b700bbef4011c5df77cc00300bbef422dc02efbd0000f77ddf31abc00177cc0470005df316dc0000ba00000000060000380037948b700002e81abc5df77cc
noncomputable def c6166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x116ddf4c2e5b560bcf0d81168008c2e0000fbcce09ab68008c2e6adb77d30b9ab6ddf79e1045b77de78411680179e10000000ca05ab680179e1000177de7840000065382
noncomputable def c6166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2395584003024) c6166tll c6166tlr
noncomputable def c6166trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16d580176bf8b56005dafc0003eef89f045a000163c000006f89f0022000dafc0005df4c465b56000100e2d5bef3c3600220bcf0d96d5bef3c360022fbcf0da2d58000403
noncomputable def c6166trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22d5beefa630022fbbe98c00882efa635b560bbe98e2d582efa635b56fbbe98c11682ef5df6adafbbd77dab680005df8b5777ddafc008ddf76bf6ada0bbd77c116beef5df
noncomputable def c6166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569237989055) c6166trl c6166trr
noncomputable def c6166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2393776274486) c6166tl c6166tr
noncomputable def c6166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2efb80177dde0bbc0018000), (unpackWindows 6 3 5 0x8822d6adb16ad6d58000), c6166t⟩
theorem c6166tll_closed : every (GhostNGram.checkLocal c6166M c6166S 2) c6166tll.values = true := by
  decide +kernel
theorem c6166tlr_closed : every (GhostNGram.checkLocal c6166M c6166S 2) c6166tlr.values = true := by
  decide +kernel
theorem c6166tl_closed : every (GhostNGram.checkLocal c6166M c6166S 2) c6166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2395584003024) c6166tll c6166tlr (by decide +kernel) c6166tll_closed c6166tlr_closed
theorem c6166trl_closed : every (GhostNGram.checkLocal c6166M c6166S 2) c6166trl.values = true := by
  decide +kernel
theorem c6166trr_closed : every (GhostNGram.checkLocal c6166M c6166S 2) c6166trr.values = true := by
  decide +kernel
theorem c6166tr_closed : every (GhostNGram.checkLocal c6166M c6166S 2) c6166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569237989055) c6166trl c6166trr (by decide +kernel) c6166trl_closed c6166trr_closed
theorem c6166t_closed : every (GhostNGram.checkLocal c6166M c6166S 2) c6166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2393776274486) c6166tl c6166tr (by decide +kernel) c6166tl_closed c6166tr_closed
noncomputable def c6166 : VerifiedNonhalting4 := ⟨c6166M,
  GhostNGram.check_neverHalts c6166M c6166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6166t_closed)⟩
noncomputable def c6167M : Machine 4 := unpackMachine4 18484967597
noncomputable def c6167t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffc00cf03f0c3fc03f2000c030fc003c4f03e
noncomputable def c6167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c6167t⟩
theorem c6167t_closed : every (GhostNGram.checkLocal c6167M c6167S 2) c6167t.values = true := by
  decide +kernel
noncomputable def c6167 : VerifiedNonhalting4 := ⟨c6167M,
  GhostNGram.check_neverHalts c6167M c6167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6167t_closed)⟩
noncomputable def c6168M : Machine 4 := unpackMachine4 18494567597
noncomputable def c6168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0ffc0ff30ffc3f33fcc3ef0f80f100c0cfc0fcbc03
noncomputable def c6168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6168t⟩
theorem c6168t_closed : every (GhostNGram.checkLocal c6168M c6168S 1) c6168t.values = true := by
  decide +kernel
noncomputable def c6168 : VerifiedNonhalting4 := ⟨c6168M,
  GhostNGram.check_neverHalts c6168M c6168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6168t_closed)⟩
noncomputable def c6169M : Machine 4 := unpackMachine4 18625815597
noncomputable def c6169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c6169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334ffcfcf0cfcf3f3ffc
noncomputable def c6169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c6169tll c6169tlr
noncomputable def c6169trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffcf3ffcff33ff343f2f0cc0f3
noncomputable def c6169trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c6169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c6169trl c6169trr
noncomputable def c6169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c6169tl c6169tr
noncomputable def c6169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6169t⟩
theorem c6169tll_closed : every (GhostNGram.checkLocal c6169M c6169S 1) c6169tll.values = true := by
  decide +kernel
theorem c6169tlr_closed : every (GhostNGram.checkLocal c6169M c6169S 1) c6169tlr.values = true := by
  decide +kernel
theorem c6169tl_closed : every (GhostNGram.checkLocal c6169M c6169S 1) c6169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c6169tll c6169tlr (by decide +kernel) c6169tll_closed c6169tlr_closed
theorem c6169trl_closed : every (GhostNGram.checkLocal c6169M c6169S 1) c6169trl.values = true := by
  decide +kernel
theorem c6169trr_closed : every (GhostNGram.checkLocal c6169M c6169S 1) c6169trr.values = true := by
  decide +kernel
theorem c6169tr_closed : every (GhostNGram.checkLocal c6169M c6169S 1) c6169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c6169trl c6169trr (by decide +kernel) c6169trl_closed c6169trr_closed
theorem c6169t_closed : every (GhostNGram.checkLocal c6169M c6169S 1) c6169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c6169tl c6169tr (by decide +kernel) c6169tl_closed c6169tr_closed
noncomputable def c6169 : VerifiedNonhalting4 := ⟨c6169M,
  GhostNGram.check_neverHalts c6169M c6169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6169t_closed)⟩
noncomputable def c6170M : Machine 4 := unpackMachine4 18625823597
noncomputable def c6170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c6170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3037c0d0c340f13ff3ffc00c400d
noncomputable def c6170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c6170tll c6170tlr
noncomputable def c6170trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf3ff340f23337ccd3f343f2
noncomputable def c6170trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c6170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c6170trl c6170trr
noncomputable def c6170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c6170tl c6170tr
noncomputable def c6170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6170t⟩
theorem c6170tll_closed : every (GhostNGram.checkLocal c6170M c6170S 1) c6170tll.values = true := by
  decide +kernel
theorem c6170tlr_closed : every (GhostNGram.checkLocal c6170M c6170S 1) c6170tlr.values = true := by
  decide +kernel
theorem c6170tl_closed : every (GhostNGram.checkLocal c6170M c6170S 1) c6170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c6170tll c6170tlr (by decide +kernel) c6170tll_closed c6170tlr_closed
theorem c6170trl_closed : every (GhostNGram.checkLocal c6170M c6170S 1) c6170trl.values = true := by
  decide +kernel
theorem c6170trr_closed : every (GhostNGram.checkLocal c6170M c6170S 1) c6170trr.values = true := by
  decide +kernel
theorem c6170tr_closed : every (GhostNGram.checkLocal c6170M c6170S 1) c6170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c6170trl c6170trr (by decide +kernel) c6170trl_closed c6170trr_closed
theorem c6170t_closed : every (GhostNGram.checkLocal c6170M c6170S 1) c6170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c6170tl c6170tr (by decide +kernel) c6170tl_closed c6170tr_closed
noncomputable def c6170 : VerifiedNonhalting4 := ⟨c6170M,
  GhostNGram.check_neverHalts c6170M c6170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6170t_closed)⟩
noncomputable def c6171M : Machine 4 := unpackMachine4 18625895597
noncomputable def c6171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfff00f133f43fc00c3c3033f0ffc
noncomputable def c6171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c6171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6171tl c6171tr
noncomputable def c6171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6171t⟩
theorem c6171tl_closed : every (GhostNGram.checkLocal c6171M c6171S 1) c6171tl.values = true := by
  decide +kernel
theorem c6171tr_closed : every (GhostNGram.checkLocal c6171M c6171S 1) c6171tr.values = true := by
  decide +kernel
theorem c6171t_closed : every (GhostNGram.checkLocal c6171M c6171S 1) c6171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6171tl c6171tr (by decide +kernel) c6171tl_closed c6171tr_closed
noncomputable def c6171 : VerifiedNonhalting4 := ⟨c6171M,
  GhostNGram.check_neverHalts c6171M c6171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6171t_closed)⟩
noncomputable def c6172M : Machine 4 := unpackMachine4 18625903597
noncomputable def c6172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc4cfdf3f4ffc00c3c3033f00f1
noncomputable def c6172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ffff43f2f0cccff
noncomputable def c6172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c6172tl c6172tr
noncomputable def c6172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6172t⟩
theorem c6172tl_closed : every (GhostNGram.checkLocal c6172M c6172S 1) c6172tl.values = true := by
  decide +kernel
theorem c6172tr_closed : every (GhostNGram.checkLocal c6172M c6172S 1) c6172tr.values = true := by
  decide +kernel
theorem c6172t_closed : every (GhostNGram.checkLocal c6172M c6172S 1) c6172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c6172tl c6172tr (by decide +kernel) c6172tl_closed c6172tr_closed
noncomputable def c6172 : VerifiedNonhalting4 := ⟨c6172M,
  GhostNGram.check_neverHalts c6172M c6172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6172t_closed)⟩
noncomputable def c6173M : Machine 4 := unpackMachine4 18702567597
noncomputable def c6173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff233383f2cfc8ff2f0c40f100c0cfcf3f30f1
noncomputable def c6173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccff30cfc33c0ffcff
noncomputable def c6173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c6173tl c6173tr
noncomputable def c6173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6173t⟩
theorem c6173tl_closed : every (GhostNGram.checkLocal c6173M c6173S 1) c6173tl.values = true := by
  decide +kernel
theorem c6173tr_closed : every (GhostNGram.checkLocal c6173M c6173S 1) c6173tr.values = true := by
  decide +kernel
theorem c6173t_closed : every (GhostNGram.checkLocal c6173M c6173S 1) c6173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c6173tl c6173tr (by decide +kernel) c6173tl_closed c6173tr_closed
noncomputable def c6173 : VerifiedNonhalting4 := ⟨c6173M,
  GhostNGram.check_neverHalts c6173M c6173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6173t_closed)⟩
noncomputable def c6174M : Machine 4 := unpackMachine4 18724967597
noncomputable def c6174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0fffc3ff3fbc3333fc0f10fc8cfc00c3c3cf0c4cfe
noncomputable def c6174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6174t⟩
theorem c6174t_closed : every (GhostNGram.checkLocal c6174M c6174S 1) c6174t.values = true := by
  decide +kernel
noncomputable def c6174 : VerifiedNonhalting4 := ⟨c6174M,
  GhostNGram.check_neverHalts c6174M c6174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6174t_closed)⟩
noncomputable def c6175M : Machine 4 := unpackMachine4 18734567597
noncomputable def c6175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff0fffcfef0cfc3f03c43f200c0cfcf0c4cfe
noncomputable def c6175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6175t⟩
theorem c6175t_closed : every (GhostNGram.checkLocal c6175M c6175S 1) c6175t.values = true := by
  decide +kernel
noncomputable def c6175 : VerifiedNonhalting4 := ⟨c6175M,
  GhostNGram.check_neverHalts c6175M c6175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6175t_closed)⟩
noncomputable def c6176M : Machine 4 := unpackMachine4 18740967597
noncomputable def c6176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0ccf03f00fc8f0fefc3fbf3fcfc0c433fc000c030fc3cff000f1
noncomputable def c6176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c6176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c6176tl c6176tr
noncomputable def c6176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c6176t⟩
theorem c6176tl_closed : every (GhostNGram.checkLocal c6176M c6176S 2) c6176tl.values = true := by
  decide +kernel
theorem c6176tr_closed : every (GhostNGram.checkLocal c6176M c6176S 2) c6176tr.values = true := by
  decide +kernel
theorem c6176t_closed : every (GhostNGram.checkLocal c6176M c6176S 2) c6176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c6176tl c6176tr (by decide +kernel) c6176tl_closed c6176tr_closed
noncomputable def c6176 : VerifiedNonhalting4 := ⟨c6176M,
  GhostNGram.check_neverHalts c6176M c6176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6176t_closed)⟩
noncomputable def c6177M : Machine 4 := unpackMachine4 18747367597
noncomputable def c6177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe0fc8cfef3fbc3100c0cfc3ff00f1
noncomputable def c6177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffffbc33f0ffcff
noncomputable def c6177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c6177tl c6177tr
noncomputable def c6177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6177t⟩
theorem c6177tl_closed : every (GhostNGram.checkLocal c6177M c6177S 1) c6177tl.values = true := by
  decide +kernel
theorem c6177tr_closed : every (GhostNGram.checkLocal c6177M c6177S 1) c6177tr.values = true := by
  decide +kernel
theorem c6177t_closed : every (GhostNGram.checkLocal c6177M c6177S 1) c6177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c6177tl c6177tr (by decide +kernel) c6177tl_closed c6177tr_closed
noncomputable def c6177 : VerifiedNonhalting4 := ⟨c6177M,
  GhostNGram.check_neverHalts c6177M c6177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6177t_closed)⟩
noncomputable def c6178M : Machine 4 := unpackMachine4 18750567597
noncomputable def c6178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff3f83f233fbc3100c0cfc03c7c33
noncomputable def c6178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6178t⟩
theorem c6178t_closed : every (GhostNGram.checkLocal c6178M c6178S 1) c6178t.values = true := by
  decide +kernel
noncomputable def c6178 : VerifiedNonhalting4 := ⟨c6178M,
  GhostNGram.check_neverHalts c6178M c6178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6178t_closed)⟩
noncomputable def c6179M : Machine 4 := unpackMachine4 18753783597
noncomputable def c6179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2f33700d3337c3203c7cfc00c4c3c00c3c3033f30f1
noncomputable def c6179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0ffff2cfc8ff2f0cf0ff
noncomputable def c6179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6179tl c6179tr
noncomputable def c6179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6179t⟩
theorem c6179tl_closed : every (GhostNGram.checkLocal c6179M c6179S 1) c6179tl.values = true := by
  decide +kernel
theorem c6179tr_closed : every (GhostNGram.checkLocal c6179M c6179S 1) c6179tr.values = true := by
  decide +kernel
theorem c6179t_closed : every (GhostNGram.checkLocal c6179M c6179S 1) c6179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6179tl c6179tr (by decide +kernel) c6179tl_closed c6179tr_closed
noncomputable def c6179 : VerifiedNonhalting4 := ⟨c6179M,
  GhostNGram.check_neverHalts c6179M c6179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6179t_closed)⟩
noncomputable def c6180M : Machine 4 := unpackMachine4 18753799597
noncomputable def c6180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8ccdf337c32f3f00f100c3c3033f30f1
noncomputable def c6180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffc0ffc3fffc8c33f0cccff
noncomputable def c6180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c6180tl c6180tr
noncomputable def c6180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6180t⟩
theorem c6180tl_closed : every (GhostNGram.checkLocal c6180M c6180S 1) c6180tl.values = true := by
  decide +kernel
theorem c6180tr_closed : every (GhostNGram.checkLocal c6180M c6180S 1) c6180tr.values = true := by
  decide +kernel
theorem c6180t_closed : every (GhostNGram.checkLocal c6180M c6180S 1) c6180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c6180tl c6180tr (by decide +kernel) c6180tl_closed c6180tr_closed
noncomputable def c6180 : VerifiedNonhalting4 := ⟨c6180M,
  GhostNGram.check_neverHalts c6180M c6180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6180t_closed)⟩
noncomputable def c6181M : Machine 4 := unpackMachine4 18753823597
noncomputable def c6181tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d671b6a3c1b59db5c8f06d67a8da3a1b59f2368e86d663b6a3c0003f39c7946d6601da3a00038003794000000006016938000180000fae71e51b59da368e8
noncomputable def c6181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb6b1b46d372dadb51b4d00331b6b8d400cdb5ce35cb6a3b46d35ab48003b1dcb5601db4940006b9c2816d67ce723c000000032810001ce70a041968edae2d
noncomputable def c6181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879563684080) c6181tll c6181tlr
noncomputable def c6181trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb6b1b6a7cb2dadb5c9f200000194e080007385382cb6a3b6a7c80005b5ce650001ae73994196ea36d55cb6bce46d34196da36d55065bc8db555ab48000382
noncomputable def c6181trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x196eb9caf3065bce72bcc00ceb9c6bf0033ce71afc196db5caf3000001bf27c000738fc9fcb6bce727cb2d58000483065a000163c00c80036bf
noncomputable def c6181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3494739823090) c6181trl c6181trr
noncomputable def c6181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3494739778381) c6181tl c6181tr
noncomputable def c6181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xe739ae72dae46da1db5c8db51b5a3600edce475c8db518da23b440018000), (unpackWindows 6 3 5 0xce5b5065b96adab48000), c6181t⟩
theorem c6181tll_closed : every (GhostNGram.checkLocal c6181M c6181S 2) c6181tll.values = true := by
  decide +kernel
theorem c6181tlr_closed : every (GhostNGram.checkLocal c6181M c6181S 2) c6181tlr.values = true := by
  decide +kernel
theorem c6181tl_closed : every (GhostNGram.checkLocal c6181M c6181S 2) c6181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879563684080) c6181tll c6181tlr (by decide +kernel) c6181tll_closed c6181tlr_closed
theorem c6181trl_closed : every (GhostNGram.checkLocal c6181M c6181S 2) c6181trl.values = true := by
  decide +kernel
theorem c6181trr_closed : every (GhostNGram.checkLocal c6181M c6181S 2) c6181trr.values = true := by
  decide +kernel
theorem c6181tr_closed : every (GhostNGram.checkLocal c6181M c6181S 2) c6181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3494739823090) c6181trl c6181trr (by decide +kernel) c6181trl_closed c6181trr_closed
theorem c6181t_closed : every (GhostNGram.checkLocal c6181M c6181S 2) c6181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3494739778381) c6181tl c6181tr (by decide +kernel) c6181tl_closed c6181tr_closed
noncomputable def c6181 : VerifiedNonhalting4 := ⟨c6181M,
  GhostNGram.check_neverHalts c6181M c6181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6181t_closed)⟩
noncomputable def c6182M : Machine 4 := unpackMachine4 18753855597
noncomputable def c6182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fc3fff0fc3f2f0cccfff3f40f133f7c3c00c3c3033f3c32
noncomputable def c6182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6182t⟩
theorem c6182t_closed : every (GhostNGram.checkLocal c6182M c6182S 1) c6182t.values = true := by
  decide +kernel
noncomputable def c6182 : VerifiedNonhalting4 := ⟨c6182M,
  GhostNGram.check_neverHalts c6182M c6182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6182t_closed)⟩
noncomputable def c6183M : Machine 4 := unpackMachine4 18753879597
noncomputable def c6183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fc3ff0fcbc33f0fccfdf3f4cfc00c3c3003c7c32
noncomputable def c6183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6183t⟩
theorem c6183t_closed : every (GhostNGram.checkLocal c6183M c6183S 1) c6183t.values = true := by
  decide +kernel
noncomputable def c6183 : VerifiedNonhalting4 := ⟨c6183M,
  GhostNGram.check_neverHalts c6183M c6183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6183t_closed)⟩
noncomputable def c6184M : Machine 4 := unpackMachine4 18753895597
noncomputable def c6184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcbf0333c3f7f0fdfc0c8f3fcfcff030fc000c3f0300cff000f1
noncomputable def c6184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c6184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c6184tl c6184tr
noncomputable def c6184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c6184t⟩
theorem c6184tl_closed : every (GhostNGram.checkLocal c6184M c6184S 2) c6184tl.values = true := by
  decide +kernel
theorem c6184tr_closed : every (GhostNGram.checkLocal c6184M c6184S 2) c6184tr.values = true := by
  decide +kernel
theorem c6184t_closed : every (GhostNGram.checkLocal c6184M c6184S 2) c6184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c6184tl c6184tr (by decide +kernel) c6184tl_closed c6184tr_closed
noncomputable def c6184 : VerifiedNonhalting4 := ⟨c6184M,
  GhostNGram.check_neverHalts c6184M c6184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6184t_closed)⟩
noncomputable def c6185M : Machine 4 := unpackMachine4 18753903597
noncomputable def c6185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3ff00f100c3c3033f03f1
noncomputable def c6185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0c83f2f0cccff
noncomputable def c6185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c6185tl c6185tr
noncomputable def c6185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6185t⟩
theorem c6185tl_closed : every (GhostNGram.checkLocal c6185M c6185S 1) c6185tl.values = true := by
  decide +kernel
theorem c6185tr_closed : every (GhostNGram.checkLocal c6185M c6185S 1) c6185tr.values = true := by
  decide +kernel
theorem c6185t_closed : every (GhostNGram.checkLocal c6185M c6185S 1) c6185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c6185tl c6185tr (by decide +kernel) c6185tl_closed c6185tr_closed
noncomputable def c6185 : VerifiedNonhalting4 := ⟨c6185M,
  GhostNGram.check_neverHalts c6185M c6185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6185t_closed)⟩
noncomputable def c6186M : Machine 4 := unpackMachine4 18753919597
noncomputable def c6186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c6186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6186t⟩
theorem c6186t_closed : every (GhostNGram.checkLocal c6186M c6186S 1) c6186t.values = true := by
  decide +kernel
noncomputable def c6186 : VerifiedNonhalting4 := ⟨c6186M,
  GhostNGram.check_neverHalts c6186M c6186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6186t_closed)⟩
noncomputable def c6187M : Machine 4 := unpackMachine4 18945767597
noncomputable def c6187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f2f0cfcfc00c0cfc03c7c3f
noncomputable def c6187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6187t⟩
theorem c6187t_closed : every (GhostNGram.checkLocal c6187M c6187S 1) c6187t.values = true := by
  decide +kernel
noncomputable def c6187 : VerifiedNonhalting4 := ⟨c6187M,
  GhostNGram.check_neverHalts c6187M c6187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6187t_closed)⟩
noncomputable def c6188M : Machine 4 := unpackMachine4 19009775597
noncomputable def c6188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd33340f10fc7ccdcff0cfc0ff00fc00c303cc3f0ffc
noncomputable def c6188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffc3f33fcccf30fcbc33f3cfff3
noncomputable def c6188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c6188tl c6188tr
noncomputable def c6188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6188t⟩
theorem c6188tl_closed : every (GhostNGram.checkLocal c6188M c6188S 1) c6188tl.values = true := by
  decide +kernel
theorem c6188tr_closed : every (GhostNGram.checkLocal c6188M c6188S 1) c6188tr.values = true := by
  decide +kernel
theorem c6188t_closed : every (GhostNGram.checkLocal c6188M c6188S 1) c6188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c6188tl c6188tr (by decide +kernel) c6188tl_closed c6188tr_closed
noncomputable def c6188 : VerifiedNonhalting4 := ⟨c6188M,
  GhostNGram.check_neverHalts c6188M c6188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6188t_closed)⟩
noncomputable def c6189M : Machine 4 := unpackMachine4 19009815597
noncomputable def c6189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcbc333f34ccdf337fcd03c4cfc3ff0f3c00c033cfcf03f1
noncomputable def c6189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff303cfcf330fff3f
noncomputable def c6189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c6189tl c6189tr
noncomputable def c6189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6189t⟩
theorem c6189tl_closed : every (GhostNGram.checkLocal c6189M c6189S 1) c6189tl.values = true := by
  decide +kernel
theorem c6189tr_closed : every (GhostNGram.checkLocal c6189M c6189S 1) c6189tr.values = true := by
  decide +kernel
theorem c6189t_closed : every (GhostNGram.checkLocal c6189M c6189S 1) c6189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c6189tl c6189tr (by decide +kernel) c6189tl_closed c6189tr_closed
noncomputable def c6189 : VerifiedNonhalting4 := ⟨c6189M,
  GhostNGram.check_neverHalts c6189M c6189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6189t_closed)⟩
noncomputable def c6190M : Machine 4 := unpackMachine4 19009823597
noncomputable def c6190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf334f0df03430dfc3400d00c40f133f003030f0f3c3ff0c0d
noncomputable def c6190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3ffccc0f20fcbc33f3ccf3f
noncomputable def c6190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c6190tl c6190tr
noncomputable def c6190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6190t⟩
theorem c6190tl_closed : every (GhostNGram.checkLocal c6190M c6190S 1) c6190tl.values = true := by
  decide +kernel
theorem c6190tr_closed : every (GhostNGram.checkLocal c6190M c6190S 1) c6190tr.values = true := by
  decide +kernel
theorem c6190t_closed : every (GhostNGram.checkLocal c6190M c6190S 1) c6190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c6190tl c6190tr (by decide +kernel) c6190tl_closed c6190tr_closed
noncomputable def c6190 : VerifiedNonhalting4 := ⟨c6190M,
  GhostNGram.check_neverHalts c6190M c6190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6190t_closed)⟩
noncomputable def c6191M : Machine 4 := unpackMachine4 19009839597
noncomputable def c6191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333fccc3f23f37fcdf0ccccdf334ffc00c0cfc03c43cd
noncomputable def c6191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc33f3cffff3f3ccff3f0fff3f
noncomputable def c6191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c6191tl c6191tr
noncomputable def c6191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6191t⟩
theorem c6191tl_closed : every (GhostNGram.checkLocal c6191M c6191S 1) c6191tl.values = true := by
  decide +kernel
theorem c6191tr_closed : every (GhostNGram.checkLocal c6191M c6191S 1) c6191tr.values = true := by
  decide +kernel
theorem c6191t_closed : every (GhostNGram.checkLocal c6191M c6191S 1) c6191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c6191tl c6191tr (by decide +kernel) c6191tl_closed c6191tr_closed
noncomputable def c6191 : VerifiedNonhalting4 := ⟨c6191M,
  GhostNGram.check_neverHalts c6191M c6191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6191t_closed)⟩
noncomputable def c6192M : Machine 4 := unpackMachine4 19009895597
noncomputable def c6192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f4ffc00c0cfc0ff3ffc
noncomputable def c6192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c6192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6192tl c6192tr
noncomputable def c6192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6192t⟩
theorem c6192tl_closed : every (GhostNGram.checkLocal c6192M c6192S 1) c6192tl.values = true := by
  decide +kernel
theorem c6192tr_closed : every (GhostNGram.checkLocal c6192M c6192S 1) c6192tr.values = true := by
  decide +kernel
theorem c6192t_closed : every (GhostNGram.checkLocal c6192M c6192S 1) c6192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6192tl c6192tr (by decide +kernel) c6192tl_closed c6192tr_closed
noncomputable def c6192 : VerifiedNonhalting4 := ⟨c6192M,
  GhostNGram.check_neverHalts c6192M c6192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6192t_closed)⟩
noncomputable def c6193M : Machine 4 := unpackMachine4 19009903597
noncomputable def c6193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff40f100c0cfc3ff03f1
noncomputable def c6193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fcbc33f0ffcff
noncomputable def c6193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c6193tl c6193tr
noncomputable def c6193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6193t⟩
theorem c6193tl_closed : every (GhostNGram.checkLocal c6193M c6193S 1) c6193tl.values = true := by
  decide +kernel
theorem c6193tr_closed : every (GhostNGram.checkLocal c6193M c6193S 1) c6193tr.values = true := by
  decide +kernel
theorem c6193t_closed : every (GhostNGram.checkLocal c6193M c6193S 1) c6193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c6193tl c6193tr (by decide +kernel) c6193tl_closed c6193tr_closed
noncomputable def c6193 : VerifiedNonhalting4 := ⟨c6193M,
  GhostNGram.check_neverHalts c6193M c6193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6193t_closed)⟩
noncomputable def c6194M : Machine 4 := unpackMachine4 19009919597
noncomputable def c6194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfd0fc80f100c0cfc33f7c33
noncomputable def c6194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6194t⟩
theorem c6194t_closed : every (GhostNGram.checkLocal c6194M c6194S 1) c6194t.values = true := by
  decide +kernel
noncomputable def c6194 : VerifiedNonhalting4 := ⟨c6194M,
  GhostNGram.check_neverHalts c6194M c6194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6194t_closed)⟩
noncomputable def c6195M : Machine 4 := unpackMachine4 19092967597
noncomputable def c6195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0cfcce0fc8cce3f38cfc3ff0f3c00c033cfcf00f1
noncomputable def c6195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff303cfcf330fff3f
noncomputable def c6195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c6195tl c6195tr
noncomputable def c6195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6195t⟩
theorem c6195tl_closed : every (GhostNGram.checkLocal c6195M c6195S 1) c6195tl.values = true := by
  decide +kernel
theorem c6195tr_closed : every (GhostNGram.checkLocal c6195M c6195S 1) c6195tr.values = true := by
  decide +kernel
theorem c6195t_closed : every (GhostNGram.checkLocal c6195M c6195S 1) c6195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c6195tl c6195tr (by decide +kernel) c6195tl_closed c6195tr_closed
noncomputable def c6195 : VerifiedNonhalting4 := ⟨c6195M,
  GhostNGram.check_neverHalts c6195M c6195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6195t_closed)⟩
noncomputable def c6196M : Machine 4 := unpackMachine4 19124967597
noncomputable def c6196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80f10fc8ffc00c0cfc0ff3ffc
noncomputable def c6196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c6196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c6196tl c6196tr
noncomputable def c6196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6196t⟩
theorem c6196tl_closed : every (GhostNGram.checkLocal c6196M c6196S 1) c6196tl.values = true := by
  decide +kernel
theorem c6196tr_closed : every (GhostNGram.checkLocal c6196M c6196S 1) c6196tr.values = true := by
  decide +kernel
theorem c6196t_closed : every (GhostNGram.checkLocal c6196M c6196S 1) c6196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c6196tl c6196tr (by decide +kernel) c6196tl_closed c6196tr_closed
noncomputable def c6196 : VerifiedNonhalting4 := ⟨c6196M,
  GhostNGram.check_neverHalts c6196M c6196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6196t_closed)⟩
noncomputable def c6197M : Machine 4 := unpackMachine4 24542567597
noncomputable def c6197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc30303383ce0f0c0f103c8cfc00c0c3c3ff03f2
noncomputable def c6197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6197t⟩
theorem c6197t_closed : every (GhostNGram.checkLocal c6197M c6197S 1) c6197t.values = true := by
  decide +kernel
noncomputable def c6197 : VerifiedNonhalting4 := ⟨c6197M,
  GhostNGram.check_neverHalts c6197M c6197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6197t_closed)⟩
noncomputable def c6198M : Machine 4 := unpackMachine4 24548967597
noncomputable def c6198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0fe0ff83c33ff00f100c0c3c33f03f2
noncomputable def c6198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6198t⟩
theorem c6198t_closed : every (GhostNGram.checkLocal c6198M c6198S 1) c6198t.values = true := by
  decide +kernel
noncomputable def c6198 : VerifiedNonhalting4 := ⟨c6198M,
  GhostNGram.check_neverHalts c6198M c6198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6198t_closed)⟩
noncomputable def c6199M : Machine 4 := unpackMachine4 24558567597
noncomputable def c6199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0f0cc3f33fc3f203f8ffc00c0cfc03c43fe
noncomputable def c6199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6199t⟩
theorem c6199t_closed : every (GhostNGram.checkLocal c6199M c6199S 1) c6199t.values = true := by
  decide +kernel
noncomputable def c6199 : VerifiedNonhalting4 := ⟨c6199M,
  GhostNGram.check_neverHalts c6199M c6199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6199t_closed)⟩
noncomputable def c6200M : Machine 4 := unpackMachine4 25089879597
noncomputable def c6200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0fc8cfd3ff4ffc00c0cfc03c43f3
noncomputable def c6200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6200t⟩
theorem c6200t_closed : every (GhostNGram.checkLocal c6200M c6200S 1) c6200t.values = true := by
  decide +kernel
noncomputable def c6200 : VerifiedNonhalting4 := ⟨c6200M,
  GhostNGram.check_neverHalts c6200M c6200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6200t_closed)⟩
noncomputable def c6201M : Machine 4 := unpackMachine4 25188967597
noncomputable def c6201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcccfe3ff8cff03c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c6201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6201t⟩
theorem c6201t_closed : every (GhostNGram.checkLocal c6201M c6201S 1) c6201t.values = true := by
  decide +kernel
noncomputable def c6201 : VerifiedNonhalting4 := ⟨c6201M,
  GhostNGram.check_neverHalts c6201M c6201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6201t_closed)⟩
noncomputable def c6202M : Machine 4 := unpackMachine4 25198567597
noncomputable def c6202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3ff83f233f8ffc00c0cfc03c43f3
noncomputable def c6202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6202t⟩
theorem c6202t_closed : every (GhostNGram.checkLocal c6202M c6202S 1) c6202t.values = true := by
  decide +kernel
noncomputable def c6202 : VerifiedNonhalting4 := ⟨c6202M,
  GhostNGram.check_neverHalts c6202M c6202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6202t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
