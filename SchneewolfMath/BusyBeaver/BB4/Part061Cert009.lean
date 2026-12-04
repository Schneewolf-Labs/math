import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c1300M : Machine 4 := unpackMachine4 731989547
noncomputable def c1300tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f3cf3f3ffcf303fc00003c00fc03c3c
noncomputable def c1300tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbffd00c8c3233f7cfdf0f4f3dfcf4ffd
noncomputable def c1300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1300tll c1300tlr
noncomputable def c1300trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf380ce333bcce0c38f0e0038c0ef03bf0e
noncomputable def c1300trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf33ff38c33f0cff33
noncomputable def c1300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1300trl c1300trr
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1300t⟩
theorem c1300tll_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tll.values = true := by
  decide +kernel
theorem c1300tlr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tlr.values = true := by
  decide +kernel
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1300tll c1300tlr (by decide +kernel) c1300tll_closed c1300tlr_closed
theorem c1300trl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300trl.values = true := by
  decide +kernel
theorem c1300trr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300trr.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1300trl c1300trr (by decide +kernel) c1300trl_closed c1300trr_closed
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 731989567
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3230c8332fcf7c3d3cf403200c7c3cfcf3f000003c00f300c3d
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33cccc33f0cff33333bf0e033830e303bc0e3c3bcce
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 2015189207
noncomputable def c1302tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03dfccc4f03d0ccc7f03100cc4f331000c4c0c0f0303f00000003c00000300f031
noncomputable def c1302tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30f0cc3cf30ffc03ff0333c03c030ffc33830ce3c338f0f2fc0c830f2fc3c8f033
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1302t⟩
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tl.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tr.values = true := by
  decide +kernel
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 3295189207
noncomputable def c1303t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00c3c300e0c338f033003c4f03d00003f000000c43032
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1303t⟩
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  decide +kernel
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 4575189207
noncomputable def c1304tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc03c303f0c00f30030c000000f000fc00330c0
noncomputable def c1304tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf4f03dfc0f4303dff3000031c00c7303d
noncomputable def c1304tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64704) c1304tlll c1304tllr
noncomputable def c1304tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2fccf4c0320c0cb333d30cf7c33d0ccf4f33d
noncomputable def c1304tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cbccf20f3cb0cf2303cbc0f2033c8ccf2
noncomputable def c1304tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1304tlrl c1304tlrr
noncomputable def c1304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197437) c1304tll c1304tlr
noncomputable def c1304trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce0c33b30ce3c338c0ceff3c800cec033bc0ce
noncomputable def c1304trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ccfcceff3383ccec3338cccef333b3cce
noncomputable def c1304trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1304trll c1304trlr
noncomputable def c1304trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fcccccf333fcccfc33300ccf033330ccc3333
noncomputable def c1304trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3f330f3cc3fc30f00c3f030f30c3c330f
noncomputable def c1304trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c1304trrl c1304trrr
noncomputable def c1304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1304trl c1304trr
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1304t⟩
theorem c1304tlll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlll.values = true := by
  decide +kernel
theorem c1304tllr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tllr.values = true := by
  decide +kernel
theorem c1304tll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64704) c1304tlll c1304tllr (by decide +kernel) c1304tlll_closed c1304tllr_closed
theorem c1304tlrl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlrl.values = true := by
  decide +kernel
theorem c1304tlrr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlrr.values = true := by
  decide +kernel
theorem c1304tlr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1304tlrl c1304tlrr (by decide +kernel) c1304tlrl_closed c1304tlrr_closed
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197437) c1304tll c1304tlr (by decide +kernel) c1304tll_closed c1304tlr_closed
theorem c1304trll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trll.values = true := by
  decide +kernel
theorem c1304trlr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trlr.values = true := by
  decide +kernel
theorem c1304trl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1304trll c1304trlr (by decide +kernel) c1304trll_closed c1304trlr_closed
theorem c1304trrl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trrl.values = true := by
  decide +kernel
theorem c1304trrr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trrr.values = true := by
  decide +kernel
theorem c1304trr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c1304trrl c1304trrr (by decide +kernel) c1304trrl_closed c1304trrr_closed
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1304trl c1304trr (by decide +kernel) c1304trl_closed c1304trr_closed
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 8415189207
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03dfc303fcc0000c7fc0000003f00003003f300
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3c0ccfc333cccc30ce3ccf430320f0c83cce
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 10975189207
noncomputable def c1306tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c0fcc0030c03c3003c00000003000fc003fc00
noncomputable def c1306tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33d3f0f4033d0ccf4003d3f303fcc0000c4f03d
noncomputable def c1306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15552) c1306tll c1306tlr
noncomputable def c1306trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cce0303830ce033380cf2030c83c32003c8000e
noncomputable def c1306trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f0c03c3c0f00c3c33333c0ccfc3300cccf333
noncomputable def c1306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1306trl c1306trr
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1306t⟩
theorem c1306tll_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tll.values = true := by
  decide +kernel
theorem c1306tlr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tlr.values = true := by
  decide +kernel
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15552) c1306tll c1306tlr (by decide +kernel) c1306tll_closed c1306tlr_closed
theorem c1306trl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trl.values = true := by
  decide +kernel
theorem c1306trr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trr.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1306trl c1306trr (by decide +kernel) c1306trl_closed c1306trr_closed
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 14815189207
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33d3f30000313c0f4f0c000003f0000c3003cc0
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc033300cfc0cce0c0c80cf20c338f033
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 16095189207
noncomputable def c1308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0323c03bf03dfc3c4f03d0c0cbf0310c3c4003100003f0003c0c4f0f1
noncomputable def c1308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33ffc0fc033f0ccfff0330c0fff0ce0c338f0ce3c0ccf03f
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1308t⟩
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tl.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tr.values = true := by
  decide +kernel
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 17375189207
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cbf0320c3c8f0f23c0f7f03d00003f000000c43032
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfc033f0ccfcf33ffc0ccf03f3c33bf0ce3c0cff03f
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 741589227
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc32f0f4c3203fbc3100c4c313030000c003c00f030c3d
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 741589247
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33c3f8c3203f8cfe30f4031c0c4c0c0003c00f033c3d
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 741589267
noncomputable def c1312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcfe30cf0fe30c80fe33fbc3dc0c4c3df030000f000c0c00c7032
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1312t⟩
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  decide +kernel
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 741589327
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cc0fef0f4c3233fbc0c00c400c0003c003030c3d
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 741589427
noncomputable def c1314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3330c80fe33f803130f4c3c0003c00f0f3c3d
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1314t⟩
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  decide +kernel
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 741589447
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3303f8c32f0c8cfe30f4031f0c4c3c0003c00f0f3c3d
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 741589467
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cc0fe30cbc3233f803130f4c3c0003c00f0f3c3d
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 741589487
noncomputable def c1317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3330c80fe33f803130f4c3c0003c00f0f3c3d
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1317t⟩
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  decide +kernel
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 741589567
noncomputable def c1318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3330c80fe33f803130f4c3c0003c00f0f3c3d
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1318t⟩
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  decide +kernel
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 744789207
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0fe33fbcfe30f7c3d0003c0000c4c32
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 747989207
noncomputable def c1320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cc0fe30fbc3e33fbc3d30c80310003c0030f7c32
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1320t⟩
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  decide +kernel
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 757589227
noncomputable def c1321t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0ccf03d0c0c830fe0033003cc00003f000000300031
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1321t⟩
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321t.values = true := by
  decide +kernel
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 757589327
noncomputable def c1322tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f0c0ff303f3c0fcc000f0000003f000ff003ff00
noncomputable def c1322tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc3cc33f30cffc30fc0c3c033f00c0f033fc0c
noncomputable def c1322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c1322tll c1322tlr
noncomputable def c1322trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc8ff3d0c0c83c323c0f4fc3d00f300031030c4f33d
noncomputable def c1322trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f33fcccf0f33f3ccfc330c3f83cfe3c0ccf333
noncomputable def c1322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1322trl c1322trr
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1322t⟩
theorem c1322tll_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tll.values = true := by
  decide +kernel
theorem c1322tlr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tlr.values = true := by
  decide +kernel
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c1322tll c1322tlr (by decide +kernel) c1322tll_closed c1322tlr_closed
theorem c1322trl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322trl.values = true := by
  decide +kernel
theorem c1322trr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322trr.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1322trl c1322trr (by decide +kernel) c1322trl_closed c1322trr_closed
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 757589367
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0f403cc000c40ccc00330f0cc3f330fc0cff300f00cfcc000000fc003fc00fc300f30c
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfcc30f30f3ccfc330f3f8f0333cccc333e0c0f83c3e00cc8f33d0c0c83c3203cc830fe
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 757589427
noncomputable def c1324t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0ccf03d0c0c830fe0c3f003fc00003f0003c0f00031
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1324t⟩
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324t.values = true := by
  decide +kernel
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 757589467
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc30320c3f8003100003f00000ff0f03d
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 757589547
noncomputable def c1326t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff8f0330c0c830fe0cff8003103fc403fc00003f00003ff0f03d
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1326t⟩
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  decide +kernel
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 3320789207
noncomputable def c1327tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcfc4ff1ffc70310003c0000c43f1
noncomputable def c1327tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbffd30cb3fdf0f70fd0ff4ffd
noncomputable def c1327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1327tll c1327tlr
noncomputable def c1327trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c1327trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3ffbffef0ccccf
noncomputable def c1327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1327trl c1327trr
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1327t⟩
theorem c1327tll_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tll.values = true := by
  decide +kernel
theorem c1327tlr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tlr.values = true := by
  decide +kernel
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1327tll c1327tlr (by decide +kernel) c1327tll_closed c1327tlr_closed
theorem c1327trl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327trl.values = true := by
  decide +kernel
theorem c1327trr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327trr.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1327trl c1327trr (by decide +kernel) c1327trl_closed c1327trr_closed
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 4600789207
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd0ff4ffd33f4c3df0f7cfd3fc7cf10fc40310003c0033c7ff1
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcffffb3fe3ffbc33f3fb0fe33fbc3e0fcb03e03f83fe
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 5880789207
noncomputable def c1329tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3fc7ff100f70310fc7c000000c0000c73f1
noncomputable def c1329tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb0f233cbcf2fff4c320ff73fd3ff40f2
noncomputable def c1329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1329tll c1329tlr
noncomputable def c1329trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cfc333ffbffe00cfcfe0ffb0feffc80fe33fb3fe
noncomputable def c1329trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfc03cc0ff03cccf
noncomputable def c1329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1329trl c1329trr
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1329t⟩
theorem c1329tll_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tll.values = true := by
  decide +kernel
theorem c1329tlr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tlr.values = true := by
  decide +kernel
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1329tll c1329tlr (by decide +kernel) c1329tll_closed c1329tlr_closed
theorem c1329trl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329trl.values = true := by
  decide +kernel
theorem c1329trr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329trr.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1329trl c1329trr (by decide +kernel) c1329trl_closed c1329trr_closed
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 16120789207
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd0fc4c3d0003c0000c7c3d
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffef0cccfff3f83fe0fc80fe33f8ffe
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 17400789207
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd0fc4c3d0003c0000c7c3d
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefffbc3333fbcfe0fcbc3e03f83fe
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 18680789207
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320fc83fd3ff7ffd0fc4c3d0003c0000c7c3d
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe33fbcfe0ffbc33
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 3323989207
noncomputable def c1333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f233cb3fd30cbcf2f0f703d30f40310003c00c0c70fd
noncomputable def c1333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc33f03fccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1333t⟩
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tl.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tr.values = true := by
  decide +kernel
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 4603989207
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303e3fcbff20fc8cf2f3cb3f2c0c8c3df0f40310003c00c0c4c32
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc33f03fccffffb3fe3ffbcfec3f8cfe0ff8c33
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 5883989207
noncomputable def c1335tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb03d30f7c3d00c70310000c00f00003d
noncomputable def c1335tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe3fcbff203f83f2c3c8cf2f3cb3f2
noncomputable def c1335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1335tll c1335tlr
noncomputable def c1335trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f033f0cc00f3ffbffef3f83fecff8033
noncomputable def c1335trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff03c0cfc33fccf
noncomputable def c1335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1335trl c1335trr
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1335t⟩
theorem c1335tll_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tll.values = true := by
  decide +kernel
theorem c1335tlr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tlr.values = true := by
  decide +kernel
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1335tll c1335tlr (by decide +kernel) c1335tll_closed c1335tlr_closed
theorem c1335trl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335trl.values = true := by
  decide +kernel
theorem c1335trr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335trr.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1335trl c1335trr (by decide +kernel) c1335trl_closed c1335trr_closed
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 16123989207
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3f7ffd30c8c3d0003c0000c7c3d
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcffe33fbcfe0ffbffe
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 17403989207
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8c320fc8c3d0003c0000c7c3d
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcffe33fbcfe0ffbffe
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 18683989207
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe30c83f203f8c3d0003c0000c7c3d
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc330ff8ffefffbc3f
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 3327189207
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320c3c800fdc03f43032f00c4c03d00003f000000c4f03d
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3c30cfcc33c03cfcc3f8f03300fcbc3f20c3f8f00f
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 5887189207
noncomputable def c1340tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d3c0f4003dc00f4c03dfc0000031000003000cc0030031
noncomputable def c1340tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fecc3fb30f23c3cbf0f2303cbc0f20c0c800f2c03c830f2
noncomputable def c1340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c1340tll c1340tlr
noncomputable def c1340trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00ffc03f000f0c03f300ff00ccf033fc3f80033300cc000f
noncomputable def c1340trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cffcf3fc3cf0cf3f33cf00f3f03cfc033cc0cff033cc3cf
noncomputable def c1340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c1340trl c1340trr
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1340t⟩
theorem c1340tll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tll.values = true := by
  decide +kernel
theorem c1340tlr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlr.values = true := by
  decide +kernel
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c1340tll c1340tlr (by decide +kernel) c1340tll_closed c1340tlr_closed
theorem c1340trl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trl.values = true := by
  decide +kernel
theorem c1340trr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trr.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c1340trl c1340trr (by decide +kernel) c1340trl_closed c1340trr_closed
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 12287189207
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303203cf4ff3d3c0f40031000f4fc3d0cf03fc00ffc03f0000000030000f003f3c0
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0f03c3f0f0c03cff330003c0c0f3f0cc00333c0cc30fe003c80cf20f3f80f33
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 17407189207
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc30fe3c0ccf03d00003f000000c43032
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 18687189207
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc30fe3c3fbf0fe3c0f7f03d00003f000000c43032
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ff00ffc33ff3cffcf0ff3c0fff03f0c3fff0ff
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 22527189207
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff0cff83ffe3c0ccf03d0c0c8003100003f00003fc430fe
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 1986397367
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf30ccc32f0cbc33f0f403130f400c0003c00c030032
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 1986397567
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4c31f0c4c3d00f303c0003000f000031
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc0f033cccff3cbc33f0c80f233c8c0f
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 3266397527
noncomputable def c1347tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc0c3f0f0fcfc3f0f03c00003f00003f03f03c
noncomputable def c1347tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc7fffc000c43ffc3cff3f3fc03ff0fffc
noncomputable def c1347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c1347tll c1347tlr
noncomputable def c1347trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc830320cfcbc3fdf00f4f03df03f7cffd
noncomputable def c1347trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf0cf3cf3cfff30c3ccf0f33cfcc30cf
noncomputable def c1347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1347trl c1347trr
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1347t⟩
theorem c1347tll_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tll.values = true := by
  decide +kernel
theorem c1347tlr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tlr.values = true := by
  decide +kernel
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c1347tll c1347tlr (by decide +kernel) c1347tll_closed c1347tlr_closed
theorem c1347trl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347trl.values = true := by
  decide +kernel
theorem c1347trr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347trr.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1347trl c1347trr (by decide +kernel) c1347trl_closed c1347trr_closed
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 4549597207
noncomputable def c1348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033f00ef0cf0cf30c8c3df0f40310003c00c0c400e
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1348t⟩
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  decide +kernel
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 4552797207
noncomputable def c1349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033f00ef0cf0cf30c8c3df0f40310003c00c0c400e
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1349t⟩
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  decide +kernel
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 4555997207
noncomputable def c1350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333fc33c038c33033cc32f0f4032c0c4000f00003130f400e
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1350t⟩
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  decide +kernel
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 4568797207
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccfc03bc32003bc33f0f7c3130f40310003c0030c4c32
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 4571997207
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf30cc00ec03bc3330cbc3d00c80310003c0030f7c32
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 4584797207
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333fc3300fb03e033cc3230f7c3dc0c4000f00003130c7c32
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 4587997207
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033f03ef0cf0cf30c8c3df0f40310003c00c0c403e
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 4591197207
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccff0cf03e30cc0cf30c8c3df0f40310003c00c0c403e
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 4603997207
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb03230c80f2c0c4c3d0003c0000c7c3d
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff0ccc0f00fb03e30cfc0f
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 8386397267
noncomputable def c1357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03030c003300c3030f00fc003000003c00cc03cc0
noncomputable def c1357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d3cf403dc0f4c3dc0c4c313c33f0c00c7c31
noncomputable def c1357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1357tll c1357tlr
noncomputable def c1357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33fcc80f2c3c8332ccc8c3200cb032f0c8f32
noncomputable def c1357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cf0f033f0cf33cfcf3fccc0f3c3ccc0f
noncomputable def c1357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1357trl c1357trr
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1357t⟩
theorem c1357tll_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tll.values = true := by
  decide +kernel
theorem c1357tlr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tlr.values = true := by
  decide +kernel
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1357tll c1357tlr (by decide +kernel) c1357tll_closed c1357tlr_closed
theorem c1357trl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trl.values = true := by
  decide +kernel
theorem c1357trr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trr.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1357trl c1357trr (by decide +kernel) c1357trl_closed c1357trr_closed
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 8386397467
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4f3d00c4f3cfcf0c3df0f3cc030f03000003c00fc0033c
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3fcf3f03c0cff0cccf2f3c8f3230cbc32fccbf33
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 8386397567
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f4fc3d030f0033c000c7f0c0ff303fc0000003f000fcc00003c
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf0c03c3c0f0cc3cf0333f0cc00f20c0c83c32033c8f333
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 9666397267
noncomputable def c1360tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30310cc4f0cfc30031f300c0c0003c00fc03c0c
noncomputable def c1360tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf433dccf4f3dc0f4c3d3cc7f3100f7c3d
noncomputable def c1360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1360tll c1360tlr
noncomputable def c1360trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3303ccc33f0ccf33c3c8cf230cb3323ccbcf2
noncomputable def c1360trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff03cf0f33cfcf3303ff0f
noncomputable def c1360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1360trl c1360trr
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1360t⟩
theorem c1360tll_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tll.values = true := by
  decide +kernel
theorem c1360tlr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tlr.values = true := by
  decide +kernel
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1360tll c1360tlr (by decide +kernel) c1360tll_closed c1360tlr_closed
theorem c1360trl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360trl.values = true := by
  decide +kernel
theorem c1360trr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360trr.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1360trl c1360trr (by decide +kernel) c1360trl_closed c1360trr_closed
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 9666397467
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3d0cf4f3d30f40310cc7c3d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3fcf3f03c0cffccfcf2f0cff32f0c8f3233c80f3
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 10949597207
noncomputable def c1362tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303130303c0c0000c7f00000000c000f000000c0
noncomputable def c1362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c8f03dfc0f4f331fc0c403310ccc7f331
noncomputable def c1362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1362tll c1362tlr
noncomputable def c1362trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330e3c03bf00e00c3bf0f2fc0c830f23c3c8300e
noncomputable def c1362trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33c30cf3c33cf00ffcc38f033fc0cff00f
noncomputable def c1362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c1362trl c1362trr
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1362t⟩
theorem c1362tll_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tll.values = true := by
  decide +kernel
theorem c1362tlr_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tlr.values = true := by
  decide +kernel
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1362tll c1362tlr (by decide +kernel) c1362tll_closed c1362tlr_closed
theorem c1362trl_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362trl.values = true := by
  decide +kernel
theorem c1362trr_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362trr.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c1362trl c1362trr (by decide +kernel) c1362trl_closed c1362trr_closed
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 10952797207
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f400f1c03c7003100003f000000c4c031
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33cf0330c33f030ecc0c8300e00c38c30e
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 10965597207
noncomputable def c1364tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03dfc303fcc0000c7fc0000003f00003003f300
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3f0ccf3330c33c030e3ccf430320f0c8f033
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1364t⟩
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tl.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 10984797207
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032fc0cbf0f13c0f7f03dfc0c430f100003f000000c4f0f1
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33ff0330c33cf0cf3ccfbf33efc0f8033e0ccf8f033
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 10987997207
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c8303efc0c830f23c3cbf03d0c0c8003100003f0003c0f4f032
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf3c03ff00f0c33ff33e3c0cc333efc0f8033e3ccfbf033
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 11003997207
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c83c323c0f4fc3d3ccf7f0c0ff303fc0000003f000fcc000031
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf0c03c3c0f0cc3cf0333f0cc0c3e033c8003e00cf8f333
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 12226397267
noncomputable def c1368tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c1368tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32fcf703230c833dccf4c3d00f703df0f4f3d
noncomputable def c1368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1368tll c1368tlr
noncomputable def c1368trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fccc0f3c3cc333ccccc3300cf033f0ccf33
noncomputable def c1368trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff0f033f0cf0c3f30fc03cc0ff03cf0f
noncomputable def c1368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1368trl c1368trr
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1368t⟩
theorem c1368tll_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tll.values = true := by
  decide +kernel
theorem c1368tlr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tlr.values = true := by
  decide +kernel
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1368tll c1368tlr (by decide +kernel) c1368tll_closed c1368tlr_closed
theorem c1368trl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368trl.values = true := by
  decide +kernel
theorem c1368trr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368trr.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1368trl c1368trr (by decide +kernel) c1368trl_closed c1368trr_closed
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 12226397447
noncomputable def c1369tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf47335800000002281000ee66a3713dfcb57d504f7f7d5f540003de9a8dc4f7f7d4b5413df8052d504f7f2d4b5400038af4d3800000000400ab38000100000fabd34e13df8057d50
noncomputable def c1369tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf14de8eeb23c52015fb48002800058a8a7a2beaff629eeafabfd3c532a3bac8078eaf44e98a7a296aff4078d1cc4e90000e66ae740005e9ab9d01e22bd13a629eea5abfd
noncomputable def c1369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951242653) c1369tll c1369tlr
noncomputable def c1369trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8a7a2953eee29eea54fbb01e3abd1c9c0788a5472701e3a951c9c0028057a2f00002bd1c5c00053573830000e660e0c0005e8e3833c537d5fb4805580003830000cd5ce0c00051ccc1f
noncomputable def c1369trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf14cb57a773c537d5e9dcf14cb52a778a7babea57cf148052a773c537d4a9de29e8a5a95f8a7ba96a57c003de8e6478a7babd3eec003ca8e6478a7a000a57e29e8afa95f
noncomputable def c1369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2379020718011) c1369trl c1369trr
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036374081234) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x6afa15f57a6b52d0a5a73357d5e5ab8057d5e82bd352a0a54bea52d480295e8e951d47300010000), (unpackWindows 7 3 5 0x114f407880ab3c52001c0028000), c1369t⟩
theorem c1369tll_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369tll.values = true := by
  decide +kernel
theorem c1369tlr_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369tlr.values = true := by
  decide +kernel
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951242653) c1369tll c1369tlr (by decide +kernel) c1369tll_closed c1369tlr_closed
theorem c1369trl_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369trl.values = true := by
  decide +kernel
theorem c1369trr_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369trr.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2379020718011) c1369trl c1369trr (by decide +kernel) c1369trl_closed c1369trr_closed
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036374081234) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 12226397467
noncomputable def c1370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c1370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320cf4f3dfcf4c3dfcf003100f7c3d
noncomputable def c1370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1370tll c1370tlr
noncomputable def c1370trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30ccff3303cc0333ccbf32f3cbc33
noncomputable def c1370trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c1370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1370trl c1370trr
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1370t⟩
theorem c1370tll_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tll.values = true := by
  decide +kernel
theorem c1370tlr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tlr.values = true := by
  decide +kernel
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1370tll c1370tlr (by decide +kernel) c1370tll_closed c1370tlr_closed
theorem c1370trl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370trl.values = true := by
  decide +kernel
theorem c1370trr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370trr.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1370trl c1370trr (by decide +kernel) c1370trl_closed c1370trr_closed
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 16066397207
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3303fccff30f7c3d0003c0000c4c32
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 17349597207
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffc0ef0c8c0ef0cfc3df0c4c3d00c4000c003c0030c4c32
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 17352797207
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03ffc0ef0cf0ff30c8c3df0f40310003c00c0c4c0e
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 17355997207
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0ff33ffc33f038c3303fcc32f0f7032c0c4000f00003130f4c0e
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 17371997207
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ccc0ef03bc3330cbc3d00c80310003c0030f400e
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 17375197207
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0cc03ff0fcc0e30cbc3230f4000f000031f0f7c0e
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 17381597207
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc3303ffc3d30c80310003c0030f4c3e
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 17384797207
noncomputable def c1378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccc3ef0f80ff30c8c3df0f40310003c00f0c7c32
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1378t⟩
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  decide +kernel
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 17387997207
noncomputable def c1379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3330fbc3e03ffc3d30c80310003c0030f7c32
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1379t⟩
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  decide +kernel
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 17391197207
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc3303ffc3d30c80310003c0030f4c3e
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 17403997207
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83f230fbc3e30f7c3d0003c0000c4c32
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccfff3ffffef3f83fe3ffbc33
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 17407197207
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc3303ffc3d30c80310003c0030f4c3e
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 18626397207
noncomputable def c1383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03ffc3d30c80310003c0030f7c33
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1383t⟩
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  decide +kernel
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 21186397247
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d3c0f7c3cc000c7c0310c33330cc00003f0003c03003cc
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3fc03f3f0fcc30ff3c0cc30f3c03f43032cc0cb30f3
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 21186397447
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f4331fff003130f7cfc0ff03c00003c0033f0ffc
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcff2f0ccc323ff7ffd33cbc3f
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 21186397567
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff03fc8f0330c3fc00313c0f403fc00003f00003ff03032
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 22466397227
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2bd62540558002b9d7cb0000a5724f90057c543cb0000a57000000022817c9e2bd65100038af59443c9e2bd6511ab3800010000000000400ab38000100962400010200790057c54
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x795eb17e393e57ac5f8c0028057aafc3560000e0c0005eb1383961a015eabc002800058a961a0001688f2c00086c93cb02bd62d5f2c0af58b57cb00021b240558000383
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3355845864349) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xae2bd40010000), (unpackWindows 12 3 5 0x7cb079624f900f27c9e793e586e1ab0156001c0028000), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3355845864349) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 22466397247
noncomputable def c1388tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25e01665b12f780029547bde000a5500048b379440000000040167480001002b520000401ef78b37944
noncomputable def c1388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7be40167775ef90b378ad026401677764b38002ca500000008a05ef9000058900002cde2540568002ca5
noncomputable def c1388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128022444396) c1388tll c1388tlr
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bde2cedf2c0048b3b7cb4bde2cedf2d2f780557cb7bdf9bc5f2c09780557cb7bde0155f2c0028059bb700019bc520df258059b9f92ce000120def90002ae57c960000e08002800068a015a000120d2f7e6f17cb
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1303791020773) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xb22cdc0010000), (unpackWindows 10 3 5 0x1ef93def4bde04bc056be4b0013259c0028000), c1388t⟩
theorem c1388tll_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tll.values = true := by
  decide +kernel
theorem c1388tlr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tlr.values = true := by
  decide +kernel
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128022444396) c1388tll c1388tlr (by decide +kernel) c1388tll_closed c1388tlr_closed
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1303791020773) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 22466397327
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f40f0c0cf300031ff003ff0000003f00003003f3c0
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fcff3303fcc30ff0f0c8f0333fcf403fd0c0c8fc33
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 22466397347
noncomputable def c1390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03d030f400310fc3033cc000f7f3c00c033fc0000003f000ffc003c0c
noncomputable def c1390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff0f3fc0cf33fccc00f303fcc3c323c0cc03fd03cf4ff3d0c0c8fc33
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1390t⟩
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tl.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tr.values = true := by
  decide +kernel
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 22466397447
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff4f03d3c3f43ffc00003f0000cff00031
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc30ff0cffcf03303ff4fffd0c0c80ff3
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 22466397547
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc30ff03ff430323c0cc00313c0f433fc00003f0000fff003fd
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 23755997207
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff230c83f2cfc8c3df0f40310003c00c0c4032
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0cc0ffc3fcfceff383ce033b0cecf38c33
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 23759197207
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c320fc8c3d0003c0000c7c3d
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffc330f38fceff380ff
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 23784797207
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbcfd3ff7ffd30f7c3d0003c0000c4cfd
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cc0ff0ff8ffefff8cff
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 23787997207
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e30cbc320fc8c3d0003c0000c7c3d
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffffef3f83fe3ffbc33
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 23791197207
noncomputable def c1397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccffefff80ff0fcbc3d30c80310003c0030f43fe
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1397t⟩
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  decide +kernel
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 23803997207
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33ffcfff0ccffefff80ff0fcbc3d30c80310003c0030f43fe
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 25026397247
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32c3f73fd30f7031c0f7c3dff33ccc3f33c0c0003c003330031
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcff3ffcc3f333cfcf3cfcf0ff
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 25026397447
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd30f7c3df3f4ffc0003c0033f0031
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f303ffcff
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 2306277247
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c310cc4031c0c4c31c300ccc00030000303ccc
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcf200cfc3330cbc323cc7f31c034cf2
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 3586277247
noncomputable def c1402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc4ccc00000c0c303ccc
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c033f0cccf2fcc700d30cbcf2
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1402t⟩
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 4866277247
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc7ccc00c703103330cc00000c0c300ccc
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03fcf200ccc33c0c8c32fcc400dc034cf2
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 8706277247
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7ccc00c70313033c0c00000c0c300ccc
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8033f0ccc323cc7f31c034cf2
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 15106277247
noncomputable def c1405tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff00c0c0f033c03f030c03303c000000c000303cc0
noncomputable def c1405tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700dccc4f31fcc4031c0c4fcc3333cccff30331
noncomputable def c1405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1405tll c1405tlr
noncomputable def c1405trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff230c8cf2f3cbf0dc33730df03430d3c373cd
noncomputable def c1405trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffffff0fc0fff3fc3f3cfcc0f3c0cfc33c3cc03f
noncomputable def c1405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1405trl c1405trr
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1405t⟩
theorem c1405tll_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tll.values = true := by
  decide +kernel
theorem c1405tlr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tlr.values = true := by
  decide +kernel
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1405tll c1405tlr (by decide +kernel) c1405tll_closed c1405tlr_closed
theorem c1405trl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405trl.values = true := by
  decide +kernel
theorem c1405trr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405trr.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1405trl c1405trr (by decide +kernel) c1405trl_closed c1405trr_closed
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 16386277247
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc7031f0c43313333ccc00000c0c300031
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3c8033f0cfc32fcc700d30c8cf2
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 17666277247
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc4ccc00000c0c303ccc
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3c8033f0cfc32fcc700d30c8cf2
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 2306317247
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31f33003130c40cc00030000300ccc
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00ccc33f0cfc32003700d30c8cf2
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 3586317247
noncomputable def c1409tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc033330c03c303f0c030303c0c00000000c0c030030c0
noncomputable def c1409tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccccf3330ccc33333cccc3c333f0ccf033030cccc3300ccc
noncomputable def c1409tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c1409tlll c1409tllr
noncomputable def c1409tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3331cccc7033130cc7c331f00c7cc31ccf300031c00c40331
noncomputable def c1409tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc370c0d33037cc0d30037c00dfccc4000dc00340c0d
noncomputable def c1409tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1409tlrl c1409tlrr
noncomputable def c1409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1409tll c1409tlr
noncomputable def c1409trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c32cf0c8c0cd0c0cb3032ccc34f30d30c37c30d0cc37f30d
noncomputable def c1409trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330333c0ccc033f00cc3033fc3c800330c3cb30f23c3cb0033
noncomputable def c1409trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1409trll c1409trlr
noncomputable def c1409trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333333ccccfc33ff0cc3333f30cc3c33030cf0c33330cf3c33
noncomputable def c1409trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff03c3c0fcf03cfc0fc303ccc0f3c03ff00f0303fcc0f
noncomputable def c1409trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1409trrl c1409trrr
noncomputable def c1409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1409trl c1409trr
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1409t⟩
theorem c1409tlll_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tlll.values = true := by
  decide +kernel
theorem c1409tllr_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tllr.values = true := by
  decide +kernel
theorem c1409tll_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c1409tlll c1409tllr (by decide +kernel) c1409tlll_closed c1409tllr_closed
theorem c1409tlrl_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tlrl.values = true := by
  decide +kernel
theorem c1409tlrr_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tlrr.values = true := by
  decide +kernel
theorem c1409tlr_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1409tlrl c1409tlrr (by decide +kernel) c1409tlrl_closed c1409tlrr_closed
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1409tll c1409tlr (by decide +kernel) c1409tll_closed c1409tlr_closed
theorem c1409trll_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409trll.values = true := by
  decide +kernel
theorem c1409trlr_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409trlr.values = true := by
  decide +kernel
theorem c1409trl_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1409trll c1409trlr (by decide +kernel) c1409trll_closed c1409trlr_closed
theorem c1409trrl_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409trrl.values = true := by
  decide +kernel
theorem c1409trrr_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409trrr.values = true := by
  decide +kernel
theorem c1409trr_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1409trrl c1409trrr (by decide +kernel) c1409trrl_closed c1409trrr_closed
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1409trl c1409trr (by decide +kernel) c1409trl_closed c1409trr_closed
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
