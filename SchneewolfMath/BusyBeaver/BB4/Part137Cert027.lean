import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1875M : Machine 4 := unpackMachine4 11045355217
noncomputable def c1875tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0fc3c03cf0ff3c03f30000c3f0300ccc030f0
noncomputable def c1875tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33433c10ff0430c10ffc3fff0003043cc1
noncomputable def c1875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1875tll c1875tlr
noncomputable def c1875trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f830f20f3c8ffcd00f34f3cd03f340332
noncomputable def c1875trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c0f330cc3cff3e00cf8f33e03cf80333
noncomputable def c1875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c1875trl c1875trr
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1875t⟩
theorem c1875tll_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tll.values = true := by
  decide +kernel
theorem c1875tlr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tlr.values = true := by
  decide +kernel
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1875tll c1875tlr (by decide +kernel) c1875tll_closed c1875tlr_closed
theorem c1875trl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875trl.values = true := by
  decide +kernel
theorem c1875trr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875trr.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c1875trl c1875trr (by decide +kernel) c1875trl_closed c1875trr_closed
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 11109355217
noncomputable def c1876tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd03337f3f0fffc000c10fcc3f0f0000c3f0300ccc3fcf0
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cf33e3fcf803330f3c8f03e3ff3403320c3c80c3e
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1876t⟩
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tl.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 11173355217
noncomputable def c1877tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x8d32c345145a234cb451451680075d145a858234cb0000d1688d32c00d145a0025d4516a1300005c00da8580025d0036a1300000000000c0073cb0000030000974345a84c001d70d16a160
noncomputable def c1877tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x85a6070200002169e1c0800090da85a750002516a169d40000003107021e34d145168b400000da85a5d0073c000368b478d300345a2d1e34c345168b4000745a85a5d
noncomputable def c1877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50177) c1877tll c1877tlr
noncomputable def c1877trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x78d30d168b861e34d145a2e1801e345a8536a0001da85a8de878d300368b8600025168c755800076a16a3620001c00033c4800000da6171e00024368c755801e30da8536a
noncomputable def c1877trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x2550d168c8700955145a321c00090da8556b0002516a155ac025500368c870001c00da60fc01e30d16984f00001a85a240c00006a16981f00001a85a789c01e34516984f
noncomputable def c1877tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31233283982) c1877trl c1877trr
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1988569860878) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x116a10da85a85a45168345a0036914510d14400d10000c0000), (unpackWindows 6 3 6 0x78c78d30073c00090001c0000), c1877t⟩
theorem c1877tll_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tll.values = true := by
  decide +kernel
theorem c1877tlr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tlr.values = true := by
  decide +kernel
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50177) c1877tll c1877tlr (by decide +kernel) c1877tll_closed c1877tlr_closed
theorem c1877trl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877trl.values = true := by
  decide +kernel
theorem c1877trr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877trr.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31233283982) c1877trl c1877trr (by decide +kernel) c1877trl_closed c1877trr_closed
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1988569860878) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 11365355217
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3340ccdfffc000c103307f0f0ff3c03330000c3f0300fcc3f3f0
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cf33e3fcf803330f3c8f03e3ff3403320c3c80c3e
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 11493355217
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cd3ff34f0cdfffc000c103337f0f0ff3c03330000c3f0300fcc3f3f0
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f033cc03f303fccf33e3fcf8f03e0c3c83cf2030f80333
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 11621355217
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd3f337fff0ff3c3f3f000307f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3fcf800030303cf03e3f0f830f23ff3403320f3c8f33e
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 11685355217
noncomputable def c1881tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x380036926e5e000163b397800058e00000190e080044a10b4100103942d04076800058ece5e000e4b4076800392d6e5e000e4b72f5800018000000000600ed580001800000000c8040044210b41
noncomputable def c1881tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce7239433081568072cc2ab72394330b39cca10cc2055a3943309b9c8e50cc2ab73284330b39cc210cc2055b284330aadcc210cc20001285aa88156c210cc26e730843309b9cca10cc2
noncomputable def c1881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69298850) c1881tll c1881tlr
noncomputable def c1881trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2adc807283f002b28420dc00380728370000394207c00042104030001284100c00ac210837002b2841b6b39c80037ca002b0841b6aadc80037ca6e7201cb30b39c8072cc26e72000df2800a8e506da
noncomputable def c1881trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6e72394219f39c8e50867055a394219db9cca10867ce73284219eadc8e50867055b284219db9cc210867ce73084219c156c210867ce7201ca0fc0004210857ab73084219eadcca10867
noncomputable def c1881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1897436489791) c1881trl c1881trr
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2945408511170) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x390e50942108400018000), (unpackWindows 10 3 5 0x339cb739ab720057397b72f055a03b40038000), c1881t⟩
theorem c1881tll_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tll.values = true := by
  decide +kernel
theorem c1881tlr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tlr.values = true := by
  decide +kernel
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69298850) c1881tll c1881tlr (by decide +kernel) c1881tll_closed c1881tlr_closed
theorem c1881trl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881trl.values = true := by
  decide +kernel
theorem c1881trr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881trr.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1897436489791) c1881trl c1881trr (by decide +kernel) c1881trl_closed c1881trr_closed
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2945408511170) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 11749355217
noncomputable def c1882tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14bc210bc2a5ef0842f08003800369201da000163af77800058e00290842f08076800392dbdde000e4b6ef5800018000000000600ed580001800000000c8040000064382
noncomputable def c1882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x117b80037cabdee000df2a97b8072bc2bdee3942f0808b8072bc2bdee01caf080040e50bc2052e3942f0a97bca10bc200292842f0814bca10bc2bdef2842f0a97b8e50bc2
noncomputable def c1882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263036459970) c1882tll c1882tlr
noncomputable def c1882trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x117bc21085fa5ef084217c08bc21085f0011084217c00a421085f052f084217e97b807283fbdee01ca0fc00380728370000394207c0004210a2345ee01ca0fc0004210a53
noncomputable def c1882trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa5ee394217ef7b8e5085f022e394217c14b8e5085f45ee394217d17bca1085fa5ef284217c08bca1085f0011284217c00a4a1085f052f284217ef7bca1085f
noncomputable def c1882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263036459103) c1882trl c1882trr
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77661187) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x390e50942108400018000), (unpackWindows 11 3 5 0x17bde97ba2f7052e045c00a5eef01da00200038000), c1882t⟩
theorem c1882tll_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tll.values = true := by
  decide +kernel
theorem c1882tlr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tlr.values = true := by
  decide +kernel
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263036459970) c1882tll c1882tlr (by decide +kernel) c1882tll_closed c1882tlr_closed
theorem c1882trl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882trl.values = true := by
  decide +kernel
theorem c1882trr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882trr.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263036459103) c1882trl c1882trr (by decide +kernel) c1882trl_closed c1882trr_closed
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77661187) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 11813355217
noncomputable def c1883tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c1883tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3e0c3c83cf23c0f8ffcd3c334fccd3cf340332
noncomputable def c1883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1883tll c1883tlr
noncomputable def c1883trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30030c0cc300f0c03033fcf800030300c0f03
noncomputable def c1883trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0033c0ccf00f3c0f0f0303c030f0cc3c3f0f
noncomputable def c1883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1883trl c1883trr
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1883t⟩
theorem c1883tll_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tll.values = true := by
  decide +kernel
theorem c1883tlr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tlr.values = true := by
  decide +kernel
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1883tll c1883tlr (by decide +kernel) c1883tll_closed c1883tlr_closed
theorem c1883trl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trl.values = true := by
  decide +kernel
theorem c1883trr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trr.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1883trl c1883trr (by decide +kernel) c1883trl_closed c1883trr_closed
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 11941355217
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c334fccdfcfc3fff000307ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3fcf800030303cf03e3f0f830f23ff3403320f3c8f33e
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 12005355217
noncomputable def c1885tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38003692000f0821a48076800058e00000190e080004104382bdde0001638000420820101da000e4b6ef5800018000000000600ed580001800000000c806f77800392d
noncomputable def c1885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d6e3942f0ab7b8e50bc2adef2842f0af7bca10bc23b6a3942f0af7bc210bc23b6b2842f09b5bc210bc201db2842a88edac210bc2adef0842f09b5bca10bc2
noncomputable def c1885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31878875810) c1885tll c1885tlr
noncomputable def c1885trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe01ca0deb7b807283f0001084207c0000e5081f000f08420def7b80037ca0001084100ef7b8072bc26d6e01caf0ab7b8072bc2adee000df280004a10403
noncomputable def c1885trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xadee394217ef7b8e5085fadef284217ef7bca1085f6d6e394217ef7bc21085f3b6b284217db5bc21085f01db084215cedac21085fadef084217db5bca1085f
noncomputable def c1885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967654463) c1885trl c1885trr
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262982196162) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c87284a10842108200018000), (unpackWindows 8 3 5 0xbdef5bddb5b9db5bdde03b40038000), c1885t⟩
theorem c1885tll_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tll.values = true := by
  decide +kernel
theorem c1885tlr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tlr.values = true := by
  decide +kernel
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31878875810) c1885tll c1885tlr (by decide +kernel) c1885tll_closed c1885tlr_closed
theorem c1885trl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trl.values = true := by
  decide +kernel
theorem c1885trr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trr.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967654463) c1885trl c1885trr (by decide +kernel) c1885trl_closed c1885trr_closed
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262982196162) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 12069355217
noncomputable def c1886tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe000da48003c210aa200010820e08076800058ebdde0001638076800392dbdde000e4b6ef5800018000000000600ed580001800000000c8040000064382
noncomputable def c1886tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf5b8e50bc2adee3942f0ab7bca10bc2bdef2842f0807a8e50bc2bdef0842f0807aca10bc201eb0842f08f5bc210bc2adef0842f08f5bca10bc2
noncomputable def c1886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1017186978) c1886tll c1886tlr
noncomputable def c1886trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xadee01ca0fef7b807283f0001084207c0000e5081f000e01ca0def7b80037ca0001084100ef7b8072bc23d6e01caf0ab7b8072bc2adee000df280004a10403
noncomputable def c1886trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b7b8e5085fbdee394217eb7bca1085fbdef284217cf5b8e5085fbdef084217c07aca1085f01eb084217cf5bc21085fadef084217cf5bca1085f
noncomputable def c1886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1008797783) c1886trl c1886trr
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262982196162) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x390e50942108400018000), (unpackWindows 8 3 5 0xbdef5bdcf5b80f5bdde03b40038000), c1886t⟩
theorem c1886tll_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tll.values = true := by
  decide +kernel
theorem c1886tlr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tlr.values = true := by
  decide +kernel
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1017186978) c1886tll c1886tlr (by decide +kernel) c1886tll_closed c1886tlr_closed
theorem c1886trl_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886trl.values = true := by
  decide +kernel
theorem c1886trr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886trr.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1008797783) c1886trl c1886trr (by decide +kernel) c1886trl_closed c1886trr_closed
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262982196162) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 12133355217
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c334fccdfcfc3fff000307ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3fcf800030303cf03e3f0f830f23ff3403320f3c8f33e
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 12261355217
noncomputable def c1888tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0fccc3ff300c3c03c30000c03030fc0c3fc30
noncomputable def c1888tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33400c1003343ff0ff3c033f0fcfc3fff0
noncomputable def c1888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c1888tll c1888tlr
noncomputable def c1888trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f830f20f3c8ffcd00f34f3cd03f340332
noncomputable def c1888trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c0c0f0cc3c03333ccf8ff3e000cc0f33
noncomputable def c1888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1888trl c1888trr
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1888t⟩
theorem c1888tll_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tll.values = true := by
  decide +kernel
theorem c1888tlr_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tlr.values = true := by
  decide +kernel
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c1888tll c1888tlr (by decide +kernel) c1888tll_closed c1888tlr_closed
theorem c1888trl_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888trl.values = true := by
  decide +kernel
theorem c1888trr_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888trr.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1888trl c1888trr (by decide +kernel) c1888trl_closed c1888trr_closed
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 12325355217
noncomputable def c1889tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf0ff3c3ff300c3c3f0f00f0c3fc30000c03030fc0c3f330
noncomputable def c1889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0430c10f30433c10c0043c01fcfc03ff0fffc000c1
noncomputable def c1889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1889tll c1889tlr
noncomputable def c1889trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e3c0f803320c3c83cf23cf340fcd3c334fccd00f34ffcd
noncomputable def c1889trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c0f330303c330f3fcf8003300cf8f33e03cf80333
noncomputable def c1889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1889trl c1889trr
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1889t⟩
theorem c1889tll_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tll.values = true := by
  decide +kernel
theorem c1889tlr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tlr.values = true := by
  decide +kernel
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1889tll c1889tlr (by decide +kernel) c1889tll_closed c1889tlr_closed
theorem c1889trl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889trl.values = true := by
  decide +kernel
theorem c1889trr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889trr.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1889trl c1889trr (by decide +kernel) c1889trl_closed c1889trr_closed
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 12389355217
noncomputable def c1890tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003692026f0842f08000006438201da000163af77800058e0000000c804076800392d00000000600ed58000180bbd60000602f77800392d
noncomputable def c1890tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4dee01caf0937b8e50bc2bdee3942f0809b8072bc2bdef2842f080048e50bc2bdef0842f0809bca10bc24def2842f0809b8e50bc2
noncomputable def c1890tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338891111362) c1890tll c1890tlr
noncomputable def c1890trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x137b807283fbdee01ca0fc0000e5081f0001084289c003807283700132842f480004a104834dee000df2af7b80037ca00130842f480004214483
noncomputable def c1890trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdee394217ef7bca1085f026e394217d37b8e5085f0013284217c09bca1085f026f084217d37bc21085fbdef084217d37bca1085f
noncomputable def c1890tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1277233247) c1890trl c1890trr
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967655362) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x390e50942108400018000), (unpackWindows 8 3 5 0xbdee9bdc09bdeef01da00240038000), c1890t⟩
theorem c1890tll_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tll.values = true := by
  decide +kernel
theorem c1890tlr_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tlr.values = true := by
  decide +kernel
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338891111362) c1890tll c1890tlr (by decide +kernel) c1890tll_closed c1890tlr_closed
theorem c1890trl_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890trl.values = true := by
  decide +kernel
theorem c1890trr_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890trr.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1277233247) c1890trl c1890trr (by decide +kernel) c1890trl_closed c1890trr_closed
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967655362) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 12453355217
noncomputable def c1891tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f337fccd3c337fff000307f0cdff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1891tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033000ccf33e3fcf830333c0f830f20f3cbffcdfcf34ffcd00cc8fc3e
noncomputable def c1891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1891tll c1891tlr
noncomputable def c1891trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03ff00f0003ff3f3fffcc300ffc3ccff33ffcccf3333f0cffc33fcccffcf3
noncomputable def c1891trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cffff3ff0cf3fc3fff0fff33cf30ffcc3ffc0f0f03cfc0f0cc3c3f0f
noncomputable def c1891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3087) c1891trl c1891trr
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1891t⟩
theorem c1891tll_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tll.values = true := by
  decide +kernel
theorem c1891tlr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tlr.values = true := by
  decide +kernel
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1891tll c1891tlr (by decide +kernel) c1891tll_closed c1891tlr_closed
theorem c1891trl_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891trl.values = true := by
  decide +kernel
theorem c1891trr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891trr.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3087) c1891trl c1891trr (by decide +kernel) c1891trl_closed c1891trr_closed
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 12645355217
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c334fccdfcfc3fff000307ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3fcf800330303cf03e3f0f830f23ff3403320f3c8f33e
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 12709355217
noncomputable def c1893tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff303ccc3f3303fcc0fc30000c0f030fc0c3fc30
noncomputable def c1893tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f334f0cd0f33400c1ff3c3f3f0fffc030cd
noncomputable def c1893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1893tll c1893tlr
noncomputable def c1893trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f8303e3c0f830f23ff340332003c83cf2
noncomputable def c1893trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c030f0cc3c0c333ccf8ff3e000cc0c0f
noncomputable def c1893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1893trl c1893trr
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1893t⟩
theorem c1893tll_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tll.values = true := by
  decide +kernel
theorem c1893tlr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tlr.values = true := by
  decide +kernel
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1893tll c1893tlr (by decide +kernel) c1893tll_closed c1893tlr_closed
theorem c1893trl_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893trl.values = true := by
  decide +kernel
theorem c1893trr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893trr.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1893trl c1893trr (by decide +kernel) c1893trl_closed c1893trr_closed
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 12773355217
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf34ffcd3c337fff000304fccdff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c0ff3003cc03f30303cf33e3fcf8f03e0c3c83cf23f0f80033
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 14501355217
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cdfffc000c10ffc0f3f0fcfc0fff03f3c3ff303c3c00c30000c3f030ff0c033f0
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc3f3f03c0cfc3e3fcf8333f0f3c803320c3c83fcd0cf340fcd3ff34f03e
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 14693355217
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfccd00304f0cd3ffc3f3f00ffc3fff00cfc0f0f03f3c3fc30000c3f030ffcc0f3f0
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0ccfc0f3f0300cff3e0000c0f033c0f830f20f3c8ffcd03f343fcd00cc8fc3e
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 14821355217
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f03ccc333f0c3c80fcd00cc8f03e3c3343ff000304f0f0000c3f0300cfc033cd
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 14885355217
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0030433c10ff0433f0000c3f0303c3c03ff0
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0f330ccfcf03e03f3403320c3c80f3e
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 15205355217
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc13c337fff00ffc0fff00030433f03cfc0f0f0000c3f0303f3c3f3f0
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f3fcf80f330ccfc30f20f3c8ffcd03f343fcd00cc8f03e
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 15269355217
noncomputable def c1900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf34fff000304f0cd0cfc0f3f0000c3f0303c3c03ff0
noncomputable def c1900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0fcf80f330ccfc0cf20ff3403320c3c8f03e
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1900t⟩
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tl.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tr.values = true := by
  decide +kernel
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 15333355217
noncomputable def c1901tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf340fcd00304fff0fffc0f0cdfcfc033f03cfc0f0f0000c3f0303f3c03ff0
noncomputable def c1901tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f0fcfc0ff3033cc03f30ccfcf03e3fcf830f23ff3403320f3c80f33
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1901t⟩
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tl.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tr.values = true := by
  decide +kernel
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 15653355217
noncomputable def c1902tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3043ff00c00400c10c3c0f0f0000c03030fc0c033f0
noncomputable def c1902tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd3c33403cd0cf3400cd0cf043fc10c03430cd
noncomputable def c1902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1902tll c1902tlr
noncomputable def c1902trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030ccf80f3e00c0cf03e00cc830f2000f8033e
noncomputable def c1902trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc00ff00ffc033f00f0c0fc3000fc333f
noncomputable def c1902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c1902trl c1902trr
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1902t⟩
theorem c1902tll_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tll.values = true := by
  decide +kernel
theorem c1902tlr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tlr.values = true := by
  decide +kernel
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1902tll c1902tlr (by decide +kernel) c1902tll_closed c1902tlr_closed
theorem c1902trl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trl.values = true := by
  decide +kernel
theorem c1902trr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trr.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c1902trl c1902trr (by decide +kernel) c1902trl_closed c1902trr_closed
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 15781355217
noncomputable def c1903tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03c3c0fcf00cfc3fc30000c3f030030c3ff30
noncomputable def c1903tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc13f30433c13cf0400c10ffc0fff0fffc0f0c1
noncomputable def c1903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1903tll c1903tlr
noncomputable def c1903trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf23ff3403320c3c80fcd3c334fccd0cf343fcd
noncomputable def c1903trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03c0c333f03cfc3f3e3f0f8333e03cf8ff3e
noncomputable def c1903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1903trl c1903trr
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1903t⟩
theorem c1903tll_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tll.values = true := by
  decide +kernel
theorem c1903tlr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tlr.values = true := by
  decide +kernel
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1903tll c1903tlr (by decide +kernel) c1903tll_closed c1903tlr_closed
theorem c1903trl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903trl.values = true := by
  decide +kernel
theorem c1903trr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903trr.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1903trl c1903trr (by decide +kernel) c1903trl_closed c1903trr_closed
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 15973355217
noncomputable def c1904tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc033f03cfc3f3f0ffcc0f0f0000c3f030ff0c0fcf0
noncomputable def c1904tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd3cf043fc13ff04fcc1fffc000c13c30433c1
noncomputable def c1904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1904tll c1904tlr
noncomputable def c1904trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3e0c3c83cf23c0f8ffcd0cf340fcd0ff340332
noncomputable def c1904trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03c0c333f03cfc000303cf83f3e3fcf80c03
noncomputable def c1904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1904trl c1904trr
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1904t⟩
theorem c1904tll_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tll.values = true := by
  decide +kernel
theorem c1904tlr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tlr.values = true := by
  decide +kernel
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1904tll c1904tlr (by decide +kernel) c1904tll_closed c1904tlr_closed
theorem c1904trl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904trl.values = true := by
  decide +kernel
theorem c1904trr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904trr.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1904trl c1904trr (by decide +kernel) c1904trl_closed c1904trr_closed
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 16101355217
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334f0c10cf043fc10cfc03ff0000c3f0303c3c000c1
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03cf80f330ccfcf03e03f3403320c3c8333e
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 16165355217
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334f0c10cf043fc10cfc03ff0000c3f0303c3c000c1
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03cf80f330ccfcf03e03f3403320c3c8333e
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 16293355217
noncomputable def c1907tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00400c10ffc0fff0fffc033f03cfc0f0f0000c3f030fc3c3f3f0
noncomputable def c1907tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf34f3cdfc034f0cdfc3343fc13ff04f3c1fc30433c1fcf07ffc1
noncomputable def c1907tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1907tll c1907tlr
noncomputable def c1907trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf8ff3e0ccf8f33e03cf803320c3c8ffcd03f343fcdfff34f03e
noncomputable def c1907trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3f3f3fcfcf0ff0ccfcf33f0cfcc3ff33c0fc0f3f
noncomputable def c1907tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1907trl c1907trr
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1907t⟩
theorem c1907tll_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tll.values = true := by
  decide +kernel
theorem c1907tlr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tlr.values = true := by
  decide +kernel
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1907tll c1907tlr (by decide +kernel) c1907tll_closed c1907tlr_closed
theorem c1907trl_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907trl.values = true := by
  decide +kernel
theorem c1907trr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907trr.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1907trl c1907trr (by decide +kernel) c1907trl_closed c1907trr_closed
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 16485355217
noncomputable def c1908tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0f3f0fcfc0fcf0000c3f0303c3c033f0
noncomputable def c1908tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0433c13cf040cc1fffc000c13c304fcc1
noncomputable def c1908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1908tll c1908tlr
noncomputable def c1908trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c803320c3c83fcd3c33433cd03f34ffcd
noncomputable def c1908trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc333f03cfcff3e0ccf80f3e0fcf80f33
noncomputable def c1908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1908trl c1908trr
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1908t⟩
theorem c1908tll_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tll.values = true := by
  decide +kernel
theorem c1908tlr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlr.values = true := by
  decide +kernel
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1908tll c1908tlr (by decide +kernel) c1908tll_closed c1908tlr_closed
theorem c1908trl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trl.values = true := by
  decide +kernel
theorem c1908trr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trr.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1908trl c1908trr (by decide +kernel) c1908trl_closed c1908trr_closed
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 16549355217
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff04f0cd00304f0c10cf04f3f00ffc0f0f0000c3f0300cfc0fff0
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc0f3f03cf83f3e03ccc0cf23c0f8033203f343fcd0c3c8333e
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 16613355217
noncomputable def c1910tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc3f3f00ffc0fcf0000c3f0303c3c033f0
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3343fc13ff0433c100304f0c13f304f3c1
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1910tll c1910tlr
noncomputable def c1910trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3e0f3c8f03e0ccf8033203f343fcd3ff3430f2
noncomputable def c1910trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc333f03cfc03f33fcf80f33033cc0ff3
noncomputable def c1910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c1910trl c1910trr
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1910t⟩
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tll.values = true := by
  decide +kernel
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlr.values = true := by
  decide +kernel
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910trl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trl.values = true := by
  decide +kernel
theorem c1910trr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trr.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c1910trl c1910trr (by decide +kernel) c1910trl_closed c1910trr_closed
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 16677355217
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff3cbc3e0cffccd0cc80c100c3c303334cf2
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 18085355217
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80c100c3c30c00700d
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff30c33f3cffc0333cbc3e300ccc3
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 18149355217
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2fcc80f2cccbccd0cc8f32c3370c10337c3000c0c300304ccd
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cfccc3f30f33f3c0c303cc0cc3ef3cb03ef0fbf03
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 18213355217
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcff03f0cff33f300ccc3f0f8003c00fcc3
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 18405355217
noncomputable def c1915tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2efb8070c4d7dee01c3135f7b8003a2dbdee000e8b40038070c4d0000000c804000430820100000000600ed58000180bdd600006000768003a2d
noncomputable def c1915tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b6f0843134003c210c4d01db0843135b77c210c4d7dee3843136f7b8e10c4d00003843135b778e10c4dbbee38431340004210c4d
noncomputable def c1915tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967647309) c1915tlll c1915tllr
noncomputable def c1915tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db0862e8af7b800058e000e000da48003c30869200018410e08076800058e7def0843136f7bc210c4d00000190e09f7b800058e
noncomputable def c1915tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdee3842f09b778e10bc2bbee3842f09f7b8e10bc2bbee01c2f09f7b8070bc27dee000ef0af7b8003bc26dde01c2f0af7b8070bc2
noncomputable def c1915tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228607462338) c1915tlrl c1915tlrr
noncomputable def c1915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228676721741) c1915tll c1915tlr
noncomputable def c1915trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3c2189b73b6f08626fc0000e1899f0001086267c00380749b73b6e3841f88edbc2107e2bbef0842f09f7bc210bc2bdef0842f080004218403
noncomputable def c1915trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db086277eefb8e189df7dee386277ef7b8e189df7dee01d277ef7b80749df7de6000e14ef798003853bbee01d277db778e189df
noncomputable def c1915trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32614922323) c1915trll c1915trlr
noncomputable def c1915trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b66384218ef7980708630026384218c0798e10863002601c218eef98070863bbef086277df7bc2189dfbdef086277df798070863
noncomputable def c1915trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbde7084218eef9c2108636de7084218df79c2108630027084218c079c2108636de6384218df798e10863bde6384218ced9c210863
noncomputable def c1915trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228085323875) c1915trrl c1915trrr
noncomputable def c1915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887573215711) c1915trl c1915trr
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887573183426) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x108621080e1000e10c200018000), (unpackWindows 8 3 5 0xbdeefbdeefb9db76dde03b40038000), c1915t⟩
theorem c1915tlll_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tlll.values = true := by
  decide +kernel
theorem c1915tllr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tllr.values = true := by
  decide +kernel
theorem c1915tll_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967647309) c1915tlll c1915tllr (by decide +kernel) c1915tlll_closed c1915tllr_closed
theorem c1915tlrl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tlrl.values = true := by
  decide +kernel
theorem c1915tlrr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tlrr.values = true := by
  decide +kernel
theorem c1915tlr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228607462338) c1915tlrl c1915tlrr (by decide +kernel) c1915tlrl_closed c1915tlrr_closed
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228676721741) c1915tll c1915tlr (by decide +kernel) c1915tll_closed c1915tlr_closed
theorem c1915trll_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trll.values = true := by
  decide +kernel
theorem c1915trlr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trlr.values = true := by
  decide +kernel
theorem c1915trl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32614922323) c1915trll c1915trlr (by decide +kernel) c1915trll_closed c1915trlr_closed
theorem c1915trrl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trrl.values = true := by
  decide +kernel
theorem c1915trrr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trrr.values = true := by
  decide +kernel
theorem c1915trr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228085323875) c1915trrl c1915trrr (by decide +kernel) c1915trrl_closed c1915trrr_closed
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887573215711) c1915trl c1915trr (by decide +kernel) c1915trl_closed c1915trr_closed
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887573183426) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 18533355217
noncomputable def c1916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffcc3f0f8cc30cffccd0cc80c100c3c303334cf2
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1916t⟩
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  decide +kernel
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 18725355217
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccd0cc80c100c3c30f007c0d
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcf3f0fbc3333ccc3f
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 18789355217
noncomputable def c1918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffcf3f0f8cf30cffccd0cc80c100c3c303334cf2
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1918t⟩
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  decide +kernel
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 18853355217
noncomputable def c1919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3cfc3333cfc3f33cbccd0cc80c100c3c303337c3e
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1919t⟩
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  decide +kernel
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 19045355217
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3320c3c83fcd0cf340fcd3ff3400c103307f3f0000c3f030fffc0f0cd
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f0ffccfff30ccfcfcf30cfcc0f333c0f8ff3e3c3ccf3f3
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 19173355217
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cccf2f0fbc333337ccd00c3c300304332
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3ff0fc33f3cfccff
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
