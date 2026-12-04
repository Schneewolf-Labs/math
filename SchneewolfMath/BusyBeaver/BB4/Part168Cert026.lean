import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1705M : Machine 4 := unpackMachine4 14089109297
noncomputable def c1705tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5c88038cf81b004200e33e06c0106cf753519145c80e33e06c0004038cf81b0014a0001d01400001365f4050a41b000003000000000000c01b50d0000030000001d4c70c0000050e33dd28
noncomputable def c1705tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x233dd4c54014a3dd4d91d005280000140400000000c5010000131c31404881b0000d48c4206c00035231b5170e33c8744208038cf81b208200e33e06c5c86c00035232081b0000d48c
noncomputable def c1705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 149671258611820) c1705tll c1705tlr
noncomputable def c1705trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x106c00e33d48881b0038cf5200015d4d97ca8014a0038cf425c86c00e33d4800003dd4c702000140000283852900000e36d41b5000038cd606d40000e33514a1400001c0800057531ca0e
noncomputable def c1705trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x41b5233dd5d3c001075365b7f2208000e36cfd08200038db3f8208000e36cfd45c80038db3f5c88000e36cfe06d400000d0f8206c00e33d4886d400000d0f14a4000006c7c04200038db3f
noncomputable def c1705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 290387037572946) c1705trl c1705trr
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 148245091246901) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x38e33dd75364f7530e33dd4c70000c0000), (unpackWindows 20 3 6 0x8208108202208004205c882081b4206c881b0106d721b6d45e06d441b5086d414a4000100052945c8000140000), c1705t⟩
theorem c1705tll_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tll.values = true := by
  decide +kernel
theorem c1705tlr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tlr.values = true := by
  decide +kernel
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 149671258611820) c1705tll c1705tlr (by decide +kernel) c1705tll_closed c1705tlr_closed
theorem c1705trl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705trl.values = true := by
  decide +kernel
theorem c1705trr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705trr.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 290387037572946) c1705trl c1705trr (by decide +kernel) c1705trl_closed c1705trr_closed
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 148245091246901) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 18312965297
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c70ccc0c700c00c303000300cc
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc003300cc0e33c7cf130cbc0e
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 20488973297
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c40cc00c00f0c3c30cc
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccef338c323fc7ff1c034c0e
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 23048997297
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfcdcc0c8c3cd03fc4c0cd03f34c0cc300c40ff0000c033f00ffc000f1
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff0fffc03fc03ffc0ffc33ce0ff38cff230fc80ff20c03b003f
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 23049013297
noncomputable def c1709tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000cc03330cccc03c30000c03030cc0c33c30
noncomputable def c1709tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f30c0cc333303ff0cfcc033f0ccfc33ff0
noncomputable def c1709tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c1709tlll c1709tllr
noncomputable def c1709tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c4c0f1033c4cf31300c4cc3130cc400f1
noncomputable def c1709tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333400cd30334c30d33fc4c00d33034cf0d
noncomputable def c1709tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1709tlrl c1709tlrr
noncomputable def c1709tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1709tll c1709tlr
noncomputable def c1709trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cb3332cfccb303230f340fcd33f373c32
noncomputable def c1709trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03b3ff20c03b33f2333cb3cf230fc8cff2
noncomputable def c1709trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1709trll c1709trlr
noncomputable def c1709trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3b30cecf3383f0ecf038330eccc3b3f0e
noncomputable def c1709trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fff0cffc0fff0f3fc00ff0c3fc0cff00ff
noncomputable def c1709trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c1709trrl c1709trrr
noncomputable def c1709tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1709trl c1709trr
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1709t⟩
theorem c1709tlll_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tlll.values = true := by
  decide +kernel
theorem c1709tllr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tllr.values = true := by
  decide +kernel
theorem c1709tll_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c1709tlll c1709tllr (by decide +kernel) c1709tlll_closed c1709tllr_closed
theorem c1709tlrl_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tlrl.values = true := by
  decide +kernel
theorem c1709tlrr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tlrr.values = true := by
  decide +kernel
theorem c1709tlr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1709tlrl c1709tlrr (by decide +kernel) c1709tlrl_closed c1709tlrr_closed
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1709tll c1709tlr (by decide +kernel) c1709tll_closed c1709tlr_closed
theorem c1709trll_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709trll.values = true := by
  decide +kernel
theorem c1709trlr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709trlr.values = true := by
  decide +kernel
theorem c1709trl_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1709trll c1709trlr (by decide +kernel) c1709trll_closed c1709trlr_closed
theorem c1709trrl_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709trrl.values = true := by
  decide +kernel
theorem c1709trrr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709trrr.values = true := by
  decide +kernel
theorem c1709trr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c1709trrl c1709trrr (by decide +kernel) c1709trrl_closed c1709trrr_closed
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1709trl c1709trr (by decide +kernel) c1709trl_closed c1709trr_closed
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 23049053297
noncomputable def c1710tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1555002f7d5c00000edeed944000aa05fad954000aaedfad95400005002edca800005bf6edca8000000000018000000bdeed180000aa000077140000005eed944
noncomputable def c1710tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x15450000038200000eddb9895000aa05ef7ab5000aaedef7ab5000000000328100000bdda328100011002ed46400011bf6ed464000aa000002810000005db9895
noncomputable def c1710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23458028158300) c1710tll c1710tlr
noncomputable def c1710trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1555bf6fd6ea000aa05fb76ca000aaedfb76ca01555002fd6ea000aa000176ba0000005ef76ca00005bdeed50e00011002f76a200011bf6f76a200000edef76ca
noncomputable def c1710trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2aabaedfb7edf01552bf6fdbb72aaba00017edf2aaba05fb7edf0022805fb7bb700228edfb7bb70022800017bb700012002f7bb700012bf6f7bb701552002fdbb7
noncomputable def c1710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23424751635359) c1710trl c1710trr
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21474837774) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 5 0xbf6fd002fdedfb705fb7bf6f7edef705ef7002f700017bf6edbdeed002ed00000), (unpackWindows 5 4 5 0x155500011000aa0000500000), c1710t⟩
theorem c1710tll_closed : every (GhostNGram.checkLocal c1710M c1710S 3) c1710tll.values = true := by
  decide +kernel
theorem c1710tlr_closed : every (GhostNGram.checkLocal c1710M c1710S 3) c1710tlr.values = true := by
  decide +kernel
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 3) c1710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23458028158300) c1710tll c1710tlr (by decide +kernel) c1710tll_closed c1710tlr_closed
theorem c1710trl_closed : every (GhostNGram.checkLocal c1710M c1710S 3) c1710trl.values = true := by
  decide +kernel
theorem c1710trr_closed : every (GhostNGram.checkLocal c1710M c1710S 3) c1710trr.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 3) c1710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23424751635359) c1710trl c1710trr (by decide +kernel) c1710trl_closed c1710trr_closed
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 3) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21474837774) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 2568997337
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0333730320c038c031000c033303033000f1
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 7688997337
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf31003c4cc3133f30c03130cc4c0cc333303330000c00c300fcc0c3cc
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0fcffc8300e0f03b30f2cf3cb3332cc0cb3c32cfccb33f2
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 8968997337
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0f1300c40c31330c4c0cc033303330000c00330cccc0cccc
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f030fcc038330eccc383332cccc8cccd333c40ccdcc0c8300e
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 14088997337
noncomputable def c1714t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc00ffcc0c80ccd00f34300e300c4300c3033030f0000c033300003000f1
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1714t⟩
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714t.values = true := by
  decide +kernel
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 15368997337
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c730f1f00c400f1c03c4c0ccf03333330000c033303ccc0c031
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033f30cfc300e3c038033f0f3373ccdc3334cccdf33373032
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 21768997337
noncomputable def c1716tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c0cc000c03330cccc0c031
noncomputable def c1716tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cff330e00cff300e3333730320c038330e
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1716t⟩
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716tl.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716tr.values = true := by
  decide +kernel
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 23048997337
noncomputable def c1717tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c43ff03033033f0000c0333000fc00ff0
noncomputable def c1717tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c80fcd33f34cccd03fc4c0cd03334c3cd
noncomputable def c1717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1717tll c1717tlr
noncomputable def c1717trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff38300e0cf380ff2033c8ccf230fc8cff2
noncomputable def c1717trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fff03ff03fff0cff00cff033fc03fc03ff
noncomputable def c1717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c1717trl c1717trr
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1717t⟩
theorem c1717tll_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tll.values = true := by
  decide +kernel
theorem c1717tlr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tlr.values = true := by
  decide +kernel
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1717tll c1717tlr (by decide +kernel) c1717tll_closed c1717tlr_closed
theorem c1717trl_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717trl.values = true := by
  decide +kernel
theorem c1717trr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717trr.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c1717trl c1717trr (by decide +kernel) c1717trl_closed c1717trr_closed
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 73037337
noncomputable def c1718tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ac780f0cd8000a03c32c00041e19ac8ef747866b201dd00f0aa800000000600056000781463ec001e053bdd00f0aa8
noncomputable def c1718tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef5803c1597bd600077c1075803c15940004335ea163ec0000a04000000328100007866457bd61e1993d
noncomputable def c1718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085449857) c1718tll c1718tlr
noncomputable def c1718trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1de80f06567d8a0000e08002800060eeb1e0002c7bbdec335ee9077a7857ba7bde9e15ee9077b0cd7ba4ac28000382
noncomputable def c1718trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef7b0ccb4cfbde9e0ad33077b0ccb4cc00e9e0ad33003a786595bbde9e1965600010cc900c1de9e0ad33
noncomputable def c1718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114177001046) c1718trl c1718trr
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3923861225) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c3203c00038000), (unpackWindows 9 3 5 0x77bd077a00758fb758fef5802b00028000), c1718t⟩
theorem c1718tll_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tll.values = true := by
  decide +kernel
theorem c1718tlr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tlr.values = true := by
  decide +kernel
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085449857) c1718tll c1718tlr (by decide +kernel) c1718tll_closed c1718tlr_closed
theorem c1718trl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trl.values = true := by
  decide +kernel
theorem c1718trr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trr.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114177001046) c1718trl c1718trr (by decide +kernel) c1718trl_closed c1718trr_closed
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3923861225) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 137037337
noncomputable def c1719tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c0cc000c03330cccc0c031
noncomputable def c1719tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33303ccc3803030cc0f300e3333730320c038330e
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1719t⟩
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719tl.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719tr.values = true := by
  decide +kernel
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 201037337
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f34c3cd03f340ccd03fc4c0cd33334c0310ffc0c0cc0cfc000300ccc003f003fc000f1
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f030cc0c0f030ff38300e0cf38030303fc803f230fc80cf2003c8c0f2333c8cff2
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 393037337
noncomputable def c1721tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc4cf3133f30c031330c4c0cc333303330000c00c300fcc0c3cc
noncomputable def c1721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0380303ccfcb3ff20c03b3f32cc3cb3c32033373032ccccb3cf2
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1721t⟩
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tl.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tr.values = true := by
  decide +kernel
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 457037337
noncomputable def c1722tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303333f30003333330000c003300ccc03f30
noncomputable def c1722tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc40c31330c4003133330c3cc33f30c031
noncomputable def c1722tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c1722tlll c1722tllr
noncomputable def c1722tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f340ccd33334cf0d33034c30d30334c00d33fc4000d333c400f1303c40cf130fc40c0d
noncomputable def c1722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1722tll c1722tlr
noncomputable def c1722trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccb33320fccb3c320c0cb30320f0c83332
noncomputable def c1722trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc383c0ecf038300ecf3cb33f2cffcb300e
noncomputable def c1722trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1722trll c1722trlr
noncomputable def c1722trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0f33030fc0c03030f00f3c030cc0c3003cff380003cf3383f0ecfc3b30ceccf3b3003
noncomputable def c1722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1722trl c1722trr
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1722t⟩
theorem c1722tlll_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tlll.values = true := by
  decide +kernel
theorem c1722tllr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tllr.values = true := by
  decide +kernel
theorem c1722tll_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c1722tlll c1722tllr (by decide +kernel) c1722tlll_closed c1722tllr_closed
theorem c1722tlr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tlr.values = true := by
  decide +kernel
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1722tll c1722tlr (by decide +kernel) c1722tll_closed c1722tlr_closed
theorem c1722trll_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722trll.values = true := by
  decide +kernel
theorem c1722trlr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722trlr.values = true := by
  decide +kernel
theorem c1722trl_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1722trll c1722trlr (by decide +kernel) c1722trll_closed c1722trlr_closed
theorem c1722trr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722trr.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1722trl c1722trr (by decide +kernel) c1722trl_closed c1722trr_closed
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 521037337
noncomputable def c1723tllll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xc47438c4a509874fa64a5000011ba424000038ea4240987438c4a503a5000718149ec8007181400000000600000040706000a280071814001438c3228
noncomputable def c1723tlllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xc520639bd6461b8647bd64cb89cdee72061b92bdbd2cadb92bdbd2c004042374ac613c38c8ac83a50c9f4c5c9ec8c9f4c5c004002374ac613cfa68ac8
noncomputable def c1723tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13500418509392) c1723tllll c1723tlllr
noncomputable def c1723tllrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xa759edee7b8cf59edee7b800422f1d56c0ac1edee7b88359edee7b8adb865dbd6461b935dbd6461b9347bd64adb9347bd6461b865dbd64adb935dbd64
noncomputable def c1723tllrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x9ec80000a01cf5aedee7b80a280000a013a500000a010ac2edee7b8835aedee7b8835a3dee7b8a75a3dee7b8cf5a3dee7b8a75aedee7b8
noncomputable def c1723tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 739336185784) c1723tllrl c1723tllrr
noncomputable def c1723tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11937966964068) c1723tlll c1723tllr
noncomputable def c1723tlrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xcb880073a31cb304073a313a50c8e2e219ec8c8e2e21cb300073a3100006191c150a28000241d00003830a010001d210a0100035210a010a28708241d
noncomputable def c1723tlrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xcb88c9f6e990016f7382c1cb893255875cb5038c6895cb50fa66895cb306255875cb8862558756eb838c50650040012566900404125669cb313255875
noncomputable def c1723tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13986628581937) c1723tlrll c1723tlrlr
noncomputable def c1723tlrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x61b8660b34161b9360b3410ac1345d93dadb8634b341adb9334b3419f5038cc1159f50fa6c1150ac04239ee9c520628b2f900422ecb7090ac0645d93d
noncomputable def c1723tlrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xcf592bdcb79cf58639cb7983592bdcb79a7592bdcb79cb9ef73a7598358639cb79834ef73a759a74ef73a759cf4ef73a759a758639cb79
noncomputable def c1723tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 757784094553) c1723tlrrl c1723tlrrr
noncomputable def c1723tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 738736709353) c1723tlrl c1723tlrr
noncomputable def c1723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 199169) c1723tll c1723tlr
noncomputable def c1723trlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xa75935dcb79cf5935dcb79a75865dcb79cf5865dcb79835935dcb79a759347cb79cf59347cb79a758647cb79cf58647cb798359347cb79835865dcb79
noncomputable def c1723trllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x91a2016000364220160014000140e0014007140e0014407140e28140000e0264140000e02adb92ac97a10ac22f19fa914140000e0200007080e02
noncomputable def c1723trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11928994041737) c1723trlll c1723trllr
noncomputable def c1723trlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x178ea6086613c000648e20ac708464ac4dc6195c7e00151ba6086285c6193e3a645c6193e3ac474000281e9874708281ec474708281e20ac000464a
noncomputable def c1723trlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xad9438cc51ead9438c98e6ad94625a8f6ad95325a8f6dd6438c8ed2dd64fa68ed2916438c72a2dd2c6257ab2dd2d3257ab2cb8943e90de
noncomputable def c1723trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6682013361294) c1723trlrl c1723trlrr
noncomputable def c1723trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10476498987038) c1723trll c1723trlr
noncomputable def c1723trrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xa759668dd96cf59668dd96a759a50dd96cf59a50dd968359668dd96dd6438cbb82dd64fa6bb820ac3050dd3ead9438cc576ad94fa6c5768359a50dd96
noncomputable def c1723trrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x834dedeadcea74dedeadcecf4dcdeadcecb9dcdeadce0b05edeadce0b05cdeadce834dcdeadce216d345e3b2613c645a9c6613d345a9c6a74dcdeadce
noncomputable def c1723trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 2296839005106) c1723trrll c1723trrlr
noncomputable def c1723trrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xcf4eedeadcecb9eedeadce0b06edeadce834eedeadcea74eedeadcea74e3deadcecf4e3deadcecb9dedeadce0b063deadce834e3deadcecb9e3deadce
noncomputable def c1723trrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xad952acd18bad95334a153613c660a153613d360a15300162ec84c3ad952acd1330014012342b0014412342bc4dc6287cbbad94634a153
noncomputable def c1723trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 210636803) c1723trrrl c1723trrrr
noncomputable def c1723trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14245850688974) c1723trrl c1723trrr
noncomputable def c1723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11928460510494) c1723trl c1723trr
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9025979140985) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 37 2 7 0x22f18bb38ea4d80660bb7a3de7b79cde4d7465d4d1c6474d146454af51ba18e533418d12ac18a0fa64c94625108c023327c6191048012323838c1c20407001c000), (unpackWindows 25 2 7 0x2b6e61bb2e7ad972e2cf5a9d6835b3d3a74e0d3613f2ccc5202c1c4de7b20ac311d9874e94004028a0014000), c1723t⟩
theorem c1723tllll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tllll.values = true := by
  decide +kernel
theorem c1723tlllr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlllr.values = true := by
  decide +kernel
theorem c1723tlll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13500418509392) c1723tllll c1723tlllr (by decide +kernel) c1723tllll_closed c1723tlllr_closed
theorem c1723tllrl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tllrl.values = true := by
  decide +kernel
theorem c1723tllrr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tllrr.values = true := by
  decide +kernel
theorem c1723tllr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 739336185784) c1723tllrl c1723tllrr (by decide +kernel) c1723tllrl_closed c1723tllrr_closed
theorem c1723tll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11937966964068) c1723tlll c1723tllr (by decide +kernel) c1723tlll_closed c1723tllr_closed
theorem c1723tlrll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlrll.values = true := by
  decide +kernel
theorem c1723tlrlr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlrlr.values = true := by
  decide +kernel
theorem c1723tlrl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13986628581937) c1723tlrll c1723tlrlr (by decide +kernel) c1723tlrll_closed c1723tlrlr_closed
theorem c1723tlrrl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlrrl.values = true := by
  decide +kernel
theorem c1723tlrrr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlrrr.values = true := by
  decide +kernel
theorem c1723tlrr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 757784094553) c1723tlrrl c1723tlrrr (by decide +kernel) c1723tlrrl_closed c1723tlrrr_closed
theorem c1723tlr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 738736709353) c1723tlrl c1723tlrr (by decide +kernel) c1723tlrl_closed c1723tlrr_closed
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 199169) c1723tll c1723tlr (by decide +kernel) c1723tll_closed c1723tlr_closed
theorem c1723trlll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trlll.values = true := by
  decide +kernel
theorem c1723trllr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trllr.values = true := by
  decide +kernel
theorem c1723trll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11928994041737) c1723trlll c1723trllr (by decide +kernel) c1723trlll_closed c1723trllr_closed
theorem c1723trlrl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trlrl.values = true := by
  decide +kernel
theorem c1723trlrr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trlrr.values = true := by
  decide +kernel
theorem c1723trlr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6682013361294) c1723trlrl c1723trlrr (by decide +kernel) c1723trlrl_closed c1723trlrr_closed
theorem c1723trl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10476498987038) c1723trll c1723trlr (by decide +kernel) c1723trll_closed c1723trlr_closed
theorem c1723trrll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trrll.values = true := by
  decide +kernel
theorem c1723trrlr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trrlr.values = true := by
  decide +kernel
theorem c1723trrl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 2296839005106) c1723trrll c1723trrlr (by decide +kernel) c1723trrll_closed c1723trrlr_closed
theorem c1723trrrl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trrrl.values = true := by
  decide +kernel
theorem c1723trrrr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trrrr.values = true := by
  decide +kernel
theorem c1723trrr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 210636803) c1723trrrl c1723trrrr (by decide +kernel) c1723trrrl_closed c1723trrrr_closed
theorem c1723trr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14245850688974) c1723trrl c1723trrr (by decide +kernel) c1723trrl_closed c1723trrr_closed
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11928460510494) c1723trl c1723trr (by decide +kernel) c1723trl_closed c1723trr_closed
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9025979140985) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 585037337
noncomputable def c1724tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf103334c331300c4cc3133cc4cccc30f303f30000c0333030330cfcc
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c03030c0383c0e0000f3cf2ccfcb3f32cf0cb3332cc3cb3ff2
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1724t⟩
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tl.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 713037337
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc300e00ccc0fcd0333403cdcc0c8c0310ffc0c0cc0f3c000300ccc030f00cfc000f1
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 2) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 777037337
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xccd4775e0d533500076b90000000ca040001dd78154cd4775e0d66a680eebd001540000a054da0007714000000006000550007714000a03baea14da0000281
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x266ebc32ae799baf0cab026603b957a79980ee55e0000ebc120db428000382000a000143b33c9dd79c10012775e70533c9dd79c12a8a0000e0a6a68000a1e
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3518920423097) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3bae03b80038000), (unpackWindows 12 3 5 0xccf299e54da4f3302673537335266a015400240028000), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3518920423097) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 841037337
noncomputable def c1727tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc300f300fcc33f30cf0c03330000c00c300f0c33330
noncomputable def c1727tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f303ccccf33003cc0c33330cc03c30cf0c30330cccc
noncomputable def c1727tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c1727tlll c1727tllr
noncomputable def c1727tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c4c33133cc400f1cff30c031ccf30cfcc0ff30cc31
noncomputable def c1727tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd30c34cf0d00334c00d333c4c3f133fc4cc0d
noncomputable def c1727tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1727tlrl c1727tlrr
noncomputable def c1727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1727tll c1727tlr
noncomputable def c1727trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc8fc32cccc8f332cc0c8f03233334c3cd33f373c32
noncomputable def c1727trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcb33f23cfcb3ff20f3cb3cf20c3cb30f23c3c8fcf2
noncomputable def c1727trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c1727trll c1727trlr
noncomputable def c1727trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3b3f0ecc33b3cce0cc3b330ecc0383c0ecf0383f0e
noncomputable def c1727trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f330cccf33330fccf3c330c0cf30330f0cc0333
noncomputable def c1727trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c1727trrl c1727trrr
noncomputable def c1727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1727trl c1727trr
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1727t⟩
theorem c1727tlll_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tlll.values = true := by
  decide +kernel
theorem c1727tllr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tllr.values = true := by
  decide +kernel
theorem c1727tll_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c1727tlll c1727tllr (by decide +kernel) c1727tlll_closed c1727tllr_closed
theorem c1727tlrl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tlrl.values = true := by
  decide +kernel
theorem c1727tlrr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tlrr.values = true := by
  decide +kernel
theorem c1727tlr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1727tlrl c1727tlrr (by decide +kernel) c1727tlrl_closed c1727tlrr_closed
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1727tll c1727tlr (by decide +kernel) c1727tll_closed c1727tlr_closed
theorem c1727trll_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trll.values = true := by
  decide +kernel
theorem c1727trlr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trlr.values = true := by
  decide +kernel
theorem c1727trl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c1727trll c1727trlr (by decide +kernel) c1727trll_closed c1727trlr_closed
theorem c1727trrl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trrl.values = true := by
  decide +kernel
theorem c1727trrr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trrr.values = true := by
  decide +kernel
theorem c1727trr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c1727trrl c1727trrr (by decide +kernel) c1727trrl_closed c1727trrr_closed
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1727trl c1727trr (by decide +kernel) c1727trl_closed c1727trr_closed
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 1033037337
noncomputable def c1728tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc4c031330c4c3cc03330cccc33f3000cccfcc00cf0cccc0003000cc033300fcc0c0cc
noncomputable def c1728tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cd03334cccd33c34cc0d30c34c0cd33fc403f130fc40cf1003c4c0f1333c4c00d
noncomputable def c1728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1728tll c1728tlr
noncomputable def c1728trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0e0cc3b330e0f038300ecc03b3c0eccfcb30f2cf3cb3332cc0cb3c32cfccb3ff2
noncomputable def c1728trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f33ccccc3f3300ccc3c33cf0cc33330c0cf33cecff383cce0c33b30cecf33b3033
noncomputable def c1728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1728trl c1728trr
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1728t⟩
theorem c1728tll_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tll.values = true := by
  decide +kernel
theorem c1728tlr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tlr.values = true := by
  decide +kernel
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1728tll c1728tlr (by decide +kernel) c1728tll_closed c1728tlr_closed
theorem c1728trl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trl.values = true := by
  decide +kernel
theorem c1728trr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trr.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1728trl c1728trr (by decide +kernel) c1728trl_closed c1728trr_closed
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 1097037337
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c0cc000c03330cccc0c031
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333ccc3803330cccf300e3333730320c038330e
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 1161037337
noncomputable def c1730tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4c3cc33f30c03100fc0c0cc000c033300fcc0cccc
noncomputable def c1730tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd303340ccd33334030d33cc400f103fc40f0d
noncomputable def c1730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1730tll c1730tlr
noncomputable def c1730trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f2cc3c80cf2cf3cb3f32cc0cb3c32cccc800f2
noncomputable def c1730trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33030cc03330cccc33ce0c0383c0e033383fce
noncomputable def c1730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1730trl c1730trr
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1730t⟩
theorem c1730tll_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tll.values = true := by
  decide +kernel
theorem c1730tlr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tlr.values = true := by
  decide +kernel
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1730tll c1730tlr (by decide +kernel) c1730tll_closed c1730tlr_closed
theorem c1730trl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trl.values = true := by
  decide +kernel
theorem c1730trr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trr.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1730trl c1730trr (by decide +kernel) c1730trl_closed c1730trr_closed
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 1225037337
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff30c0380333033cc00f103334c0cc000c03330300c73032
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
