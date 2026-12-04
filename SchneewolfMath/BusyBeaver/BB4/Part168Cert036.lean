import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2122M : Machine 4 := unpackMachine4 457109597
noncomputable def c2122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd333f400f103fc40f3d03ff0c031000c003f0303f00f31
noncomputable def c2122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c33ce0ff3833c30cfc83ff233ff73032033c8300e
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2122t⟩
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tl.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tr.values = true := by
  decide +kernel
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 457117597
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3d00cc40f31003c40ffc000c0c0fc00ff0c031
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c0cc30cf0c3ff20c3c83cf20cfc8300e
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 520973597
noncomputable def c2124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f1c03c4c0f100fc4c031000c30030303f000f1
noncomputable def c2124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c333c3830ce0cf0c0f0ecc0c8300ecc03b0f0e
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2124t⟩
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tl.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tr.values = true := by
  decide +kernel
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 520981597
noncomputable def c2125tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810000838ca0405500002812aa8f95dfb36ca3e577ecdb280000a076ca00077940000f95de500003f07180000000006000003d071800154001de500083e577ec
noncomputable def c2125tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aa92bbf784aa28000382a6d877ca9769b65df2a5d002003bf784aaa4aefda1db2803bf7240555de8a1d86d800028769b60000a1d015577e28776ca4aefdc9
noncomputable def c2125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101593729) c2125tll c2125tlr
noncomputable def c2125trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x43777caec954dddf2bb2043677caec954d9df2bb2653677caec8002bf0750e000077e2058002800050e000177a0e080005df8382000af41d438002ddf2baa
noncomputable def c2125trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x86d92bbe54e9b64aef95386d803be54e9b600ef95301552bbe54c0004aef403000a03bf0ad54dbe5763e0436001d8f994d800763e6536f95d8f80004aefc43
noncomputable def c2125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1738889178034) c2125trl c2125trr
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1735837877122) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x177e1f2bddf23be52bbc077dde87e0ef41c0038000), (unpackWindows 11 3 5 0xca6d54d821bdb285550008536c86d802a80028000), c2125t⟩
theorem c2125tll_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125tll.values = true := by
  decide +kernel
theorem c2125tlr_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125tlr.values = true := by
  decide +kernel
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101593729) c2125tll c2125tlr (by decide +kernel) c2125tll_closed c2125tlr_closed
theorem c2125trl_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125trl.values = true := by
  decide +kernel
theorem c2125trr_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125trr.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1738889178034) c2125trl c2125trr (by decide +kernel) c2125trl_closed c2125trr_closed
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1735837877122) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 520989597
noncomputable def c2126tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1300c400f1c03c4c0fc000c0c0f0f03c3c0fc
noncomputable def c2126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0037f3f13003733f130fc7c3f10cfc4f3f1
noncomputable def c2126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c2126tll c2126tlr
noncomputable def c2126trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0ef3c383f0ecfc3b0f0ecc0c8300e03c38cf0e
noncomputable def c2126trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0f33c33cf0ff0ce0c33b30ce3c33833c3
noncomputable def c2126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261902) c2126trl c2126trr
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2126t⟩
theorem c2126tll_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tll.values = true := by
  decide +kernel
theorem c2126tlr_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tlr.values = true := by
  decide +kernel
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c2126tll c2126tlr (by decide +kernel) c2126tll_closed c2126tlr_closed
theorem c2126trl_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126trl.values = true := by
  decide +kernel
theorem c2126trr_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126trr.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261902) c2126trl c2126trr (by decide +kernel) c2126trl_closed c2126trr_closed
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 521013597
noncomputable def c2127tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5400002810000000ca04b9452eebc0ce514bbaf0113400076cc443a0052ea000052eebc0000000006000540007694043a0052ea005452eebc0
noncomputable def c2127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2003b7ba4b9402979b9ce500a5e6e513400009d12e73775f28739cddd7ca187540002874002ddd7ca10173775f28405402979b9
noncomputable def c2127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98398849) c2127tll c2127tlr
noncomputable def c2127trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x110e8007536015076ea138002800040e000076ea05810e8007536ca200a5ddd4a828000382ca2003b7ba400802977752a200a5ddd66898000382
noncomputable def c2127trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca2603b748f289801445e000a03b748ca8980edd232e734bb917b39cd2ee45ece5076ea138002d2ee45e01734bb9178a89801445e
noncomputable def c2127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795673864270) c2127trl c2127trr
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723702963945) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x14b8014a5dc03b40038000), (unpackWindows 16 3 5 0x443a087739c97390173944ca89e5102a200043394172844d002a00028000), c2127t⟩
theorem c2127tll_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tll.values = true := by
  decide +kernel
theorem c2127tlr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tlr.values = true := by
  decide +kernel
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98398849) c2127tll c2127tlr (by decide +kernel) c2127tll_closed c2127tlr_closed
theorem c2127trl_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127trl.values = true := by
  decide +kernel
theorem c2127trr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127trr.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795673864270) c2127trl c2127trr (by decide +kernel) c2127trl_closed c2127trr_closed
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723702963945) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 521029597
noncomputable def c2128tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3130cc4c3fc33ff0c031303f00cfc000c00cf0003f0ccfc
noncomputable def c2128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd33f34cf0d30334cccd30034cc0d003c403f103fc4c30d
noncomputable def c2128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2128tll c2128tlr
noncomputable def c2128trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf2ccfc83f32cfccb30f20cccb3332cc0c83c32cf0c80f32
noncomputable def c2128trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0c3fce00f0c33c30c3383cce0c0383c0e03c3833ce
noncomputable def c2128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2128trl c2128trr
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2128t⟩
theorem c2128tll_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tll.values = true := by
  decide +kernel
theorem c2128tlr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tlr.values = true := by
  decide +kernel
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2128tll c2128tlr (by decide +kernel) c2128tll_closed c2128tlr_closed
theorem c2128trl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trl.values = true := by
  decide +kernel
theorem c2128trr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trr.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2128trl c2128trr (by decide +kernel) c2128trl_closed c2128trr_closed
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 521037597
noncomputable def c2129tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x331030c4cc31000c40ffc33ff0c03100ff00cfc333f000fc000c00cf0303f0c3fc
noncomputable def c2129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303233f34303233334cf0d30334c3cd330340ff13003400f103cc4cf3100fc4c30d
noncomputable def c2129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c2129tll c2129tlr
noncomputable def c2129trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xe0ffcb3ff20cfc83cf2cf3cb33f20c3c83f32cfccb3332cf0c8333203ccb30f2
noncomputable def c2129trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc30cf0c0fc30fc0c3c030cc0c03c30ff383cce0cf380f0e030383c0e0c3383003
noncomputable def c2129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2129trl c2129trr
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2129t⟩
theorem c2129tll_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tll.values = true := by
  decide +kernel
theorem c2129tlr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tlr.values = true := by
  decide +kernel
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c2129tll c2129tlr (by decide +kernel) c2129tll_closed c2129tlr_closed
theorem c2129trl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129trl.values = true := by
  decide +kernel
theorem c2129trr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129trr.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2129trl c2129trr (by decide +kernel) c2129trl_closed c2129trr_closed
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 521069597
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce0cf0f30320c0380f0e003c403f1000c0c0fc300c4c03d
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 521077597
noncomputable def c2131tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aa4fc5dfb36c900077ec0020fc5dfb00550007794000000006000003d071800000fc1c6000003f17794
noncomputable def c2131tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15477e2a765b60000a9d015577a2a7400060e328101540000a0400000032810000838ca061b60000a9d
noncomputable def c2131tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3764873426924) c2131tlll c2131tllr
noncomputable def c2131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x77e2058002bd0750e000afc1d4380005df838264b60000e080005de8382000a000143b6c962efdf1db2403bf7c4aa962efdf1002003bf7876c90000da196d877e2b765b65df8add2aa403bf7c4aa28000382
noncomputable def c2131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915549853) c2131tll c2131tlr
noncomputable def c2131trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x96d877f25580551dfc95686d877f255a1b6000895654b6fc5d8f992dbf1763e96d8002255952d800763e64b777e2ec810d800763e043777e2ec810d9df8bb254b677e2ec992d9df8bb254b777e2ec992d800763e
noncomputable def c2131trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdb2b8bbf98f6ca80efe632aab8bbf98e5b662efc4b01558bbf12e1b662efc4b2aaa03bf98e1b600efc4b000a03bf0ac00062efc4300018bbd00e1b65dfc95696d977f255b6ca80004032aab8bbf88e5b600efc4b
noncomputable def c2131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915565910) c2131trl c2131trr
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769625002) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2efc1df87e2f8bbc077dde87e0ef41c0038000), (unpackWindows 11 3 5 0xc96d52d821bdb2455480084b6c86d802a80028000), c2131t⟩
theorem c2131tlll_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tlll.values = true := by
  decide +kernel
theorem c2131tllr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tllr.values = true := by
  decide +kernel
theorem c2131tll_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3764873426924) c2131tlll c2131tllr (by decide +kernel) c2131tlll_closed c2131tllr_closed
theorem c2131tlr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tlr.values = true := by
  decide +kernel
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915549853) c2131tll c2131tlr (by decide +kernel) c2131tll_closed c2131tlr_closed
theorem c2131trl_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131trl.values = true := by
  decide +kernel
theorem c2131trr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131trr.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915565910) c2131trl c2131trr (by decide +kernel) c2131trl_closed c2131trr_closed
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769625002) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 521093597
noncomputable def c2132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1300f4c031003c403f103fc03ff0000c030f00cfc0c0fc
noncomputable def c2132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce0cf0c0f0e0c33833ce33ff7303200ff4c3fd03ff4300e
noncomputable def c2132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2132tl c2132tr
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2132t⟩
theorem c2132tl_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132tl.values = true := by
  decide +kernel
theorem c2132tr_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132tr.values = true := by
  decide +kernel
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2132tl c2132tr (by decide +kernel) c2132tl_closed c2132tr_closed
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 521101597
noncomputable def c2133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f1300f403f10c3c730f1c0fc7c031003c7c0fc000c0c0fc300c700f1
noncomputable def c2133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c33cf0f30cecfc3830ce0cf0ccf0ef3c380f0e0c038f00ec3c383f0e
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c2133t⟩
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 2) c2133tl.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 2) c2133tr.values = true := by
  decide +kernel
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 2) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 521109597
noncomputable def c2134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333f4c3fd33cf40ff1300f4c0fd003c40ffc300c4c0fc000c00cf000ff003f1
noncomputable def c2134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c0fc30cf3830ce0f3383fce0c03833f20ffc830f2cc0c80f320f3c80f0e
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2134t⟩
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tl.values = true := by
  decide +kernel
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tr.values = true := by
  decide +kernel
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 521117597
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30cf0c0f0e0c038030e0c33803f1300f4c031000c0c0fc003c73032
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 8264965597
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3133cc4ccfc000c00c30303f0cffc
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0f03833c30ff0f3ff2cf0cb3f32ccfc8300e
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 2) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 2) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 2) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 9544965597
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cb3c32330c4cf31003c4cffc300c40cfc000c0c0fc333f00c31
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c0f0f03c0c03c30cf0c3c0e0000f3ff2cfccb33f20c0380c03
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 2) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 2) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 2) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 17224965597
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0cb3f3233cc400f1cc0c8cffc300c4ccfc000c0c0fc03ff0cc31
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c0f3f03c0c33c303f0c3c0e0000f3ff2ccfc83ff20c0380c03
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 776973597
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f0340f1c3c4cf103f30fc00c3030c0f3031
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3f038cf3f334c32303bcf3
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 776981597
noncomputable def c2140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fccc0ef334c320fcf00d03c70f100c403003f30fcc0c4ccd
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2140t⟩
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  decide +kernel
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 776989597
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fccc0e30cb00e0fccccd03c70f100c403003f30fcc0c7ccd
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 777021597
noncomputable def c2142tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4cffc000c4c031033f0ccfc000c000fc303f0c3fc
noncomputable def c2142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0cc343f0d0c3340c0d30cc4cf31003c4030d
noncomputable def c2142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c2142tll c2142tlr
noncomputable def c2142trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccb3c320cccb33320c0cb30323f334f3cd3ff343c32
noncomputable def c2142trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30f03803f30cfcf3ff2cc3cb3cf2ccfc8300e
noncomputable def c2142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2142trl c2142trr
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2142t⟩
theorem c2142tll_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142tll.values = true := by
  decide +kernel
theorem c2142tlr_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142tlr.values = true := by
  decide +kernel
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c2142tll c2142tlr (by decide +kernel) c2142tll_closed c2142tlr_closed
theorem c2142trl_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142trl.values = true := by
  decide +kernel
theorem c2142trr_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142trr.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2142trl c2142trr (by decide +kernel) c2142trl_closed c2142trr_closed
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 777029597
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf30e303830e3c3bccdc3c4ccdc0c403003f30fc03c4c32
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 777069597
noncomputable def c2144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f038c3230383f333f40f1c3c70fc00c00fcc0c7cfd
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2144t⟩
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  decide +kernel
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 777101597
noncomputable def c2145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdc0f70fd3fc43f1cfc7ff133c40f1c3c70fc00c00fcc0c7cf1
noncomputable def c2145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3ff3bcce3f383f3f038c323038ffd0ff73fdfff4cce
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2145t⟩
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  decide +kernel
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 777109597
noncomputable def c2146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff433fd303f4f0fd00ff4c031003c4c0fc000c00ff003ff00ff1
noncomputable def c2146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc0ff30cf380fce0ff380ff20ffcb303233ff43ffd0cfc8300e
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2146t⟩
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146tl.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146tr.values = true := by
  decide +kernel
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 840973597
noncomputable def c2147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f338c0e33383f3c0340f1c3c70fc00c00fcc0c4c32
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2147t⟩
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  decide +kernel
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 840981597
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcce3038cce0fcf00d03c70f100c403003f30fcc0c4c32
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 840989597
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f103f30fc00c00f0c3c3031
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff33038ccec03403230cbcce
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 840997597
noncomputable def c2150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc033333bcce0fccc32c3c700dc0c403003f30fc03c4c0e
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2150t⟩
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  decide +kernel
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 841013597
noncomputable def c2151tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f764ab87c46454001df100964ab87c44dd92ae1f1005b8012ab000000000600055000779400012ae1e5191b8012ab0
noncomputable def c2151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x137602558e14b220957176ec88255c5d0258095638591500008c90000000ca04b76000091d8dd800024740028255c5d
noncomputable def c2151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c2151tll c2151tlr
noncomputable def c2151trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7bcab863e00132ae18f809bcab863e4def2ae18f805b800763e2a8a0000e0a2a88000382000a000143991b800763e
noncomputable def c2151trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7bd70fbb300135c3eecc09bd70fbb34def5c3eecd2c880efbabbb220049558000570f483000a03beeaeec880efbab
noncomputable def c2151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290771965270) c2151trl c2151trr
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261493237985) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4ab804aa00480038000), (unpackWindows 15 3 5 0x17bdd37bb237026e02deec8a591bdd89bb0096322a015400240028000), c2151t⟩
theorem c2151tll_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151tll.values = true := by
  decide +kernel
theorem c2151tlr_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151tlr.values = true := by
  decide +kernel
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c2151tll c2151tlr (by decide +kernel) c2151tll_closed c2151tlr_closed
theorem c2151trl_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151trl.values = true := by
  decide +kernel
theorem c2151trr_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151trr.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290771965270) c2151trl c2151trr (by decide +kernel) c2151trl_closed c2151trr_closed
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261493237985) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 841069597
noncomputable def c2152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f338c0e33383f3c0f40f1c3c70fc00c00fcc0c4c32
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2152t⟩
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  decide +kernel
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 841093597
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1f00f40ffc300c400f103fc03ff0000c0f0f00cfc0c0fc
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f303fccf0ce0cf383fce33ff7303230ff433fd03ff4300e
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 841101597
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc3c4cf1f3c703100c00fcc3f00f1
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcce303bc0e33383f3
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 841117597
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec3c703d30cb03100c00fcc3f00f1
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf3333bcce33cc3f3
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 2184965597
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130c80f1c3c4cf103f30fc00c3030c0f3031
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3f03cccf0fcf3f3f038cf3f3ccff3
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 4744965597
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f330383f33fccc3203c70f100c403003f30fcc0c700e
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 11144965597
noncomputable def c2158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cff3333c3f3cc38f0ecfccc0ec3c4c32c0c403003f30fc03c430e
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2158t⟩
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  decide +kernel
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 14984965597
noncomputable def c2159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffcccffcfccc0e0fccff3c3c703103c40fc00c3c3cc3f0c32
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2159t⟩
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  decide +kernel
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 17544965597
noncomputable def c2160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffcccffcfcfc0e0fccff330c80f1c3c70fc00c00fcc0c4c0e
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2160t⟩
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  decide +kernel
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 1032973597
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c40ffc00ff303fcc3ff3003cc03f00ff0000c033f00ffc0c0fc
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff333fccc3f30ff38c0f30cfcf30320c0380fcd30334c3cd33f3433ce
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 1032981597
noncomputable def c2162tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500002812ab477d62c26ad1df58b0d33477d62c34cb00077940000000060000065e91800154001de500001df9794
noncomputable def c2162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ab477e58f66ad000763dd334001d8f59a60000b1d0000000ca040003d2328156980002c740553f2fd25
noncomputable def c2162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3627905188481) c2162tll c2162tlr
noncomputable def c2162trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x196280003825698fac67a59a63eb19e92a8a0000e095353eb19e964d403bf5555a600efd650154fac67a59353eb19e9
noncomputable def c2162trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x669803beb6c00280efcab569803beb6f4c99df5546000b97a5438aa99df55469aa677d55180003f2f483
noncomputable def c2162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c2162trl c2162trr
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457337072981) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x77e4efabf2f01df97a40038000), (unpackWindows 14 3 5 0x34cd4d5a2ab5a65b4c9cd532aa6cd315a6326a54d402a80028000), c2162t⟩
theorem c2162tll_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162tll.values = true := by
  decide +kernel
theorem c2162tlr_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162tlr.values = true := by
  decide +kernel
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3627905188481) c2162tll c2162tlr (by decide +kernel) c2162tll_closed c2162tlr_closed
theorem c2162trl_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162trl.values = true := by
  decide +kernel
theorem c2162trr_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162trr.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c2162trl c2162trr (by decide +kernel) c2162trl_closed c2162trr_closed
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457337072981) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 1032989597
noncomputable def c2163tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6618001e32315500078c85618001e3200001df7794000000006000005de91800154001de52b5500078c8
noncomputable def c2163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc56a03c6aa40553eefc25ad6a03c6aa7155000091d0000000ca040003d23281ad540002475986000091d
noncomputable def c2163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c2163tll c2163tlr
noncomputable def c2163trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000143aaa90000382c3240000e0958600efc5d662a03c6aa4aac00f1ab1c33003c6ac4aa28000382
noncomputable def c2163trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa03beead98a80075460000fbbd20f15a8007546c330001d8f8aac1df763ead6a001d51958a8007546
noncomputable def c2163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769561870) c2163trl c2163trr
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480288311977) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xefbbeef01df77a40038000), (unpackWindows 13 3 5 0x61982ab0cc5558ae2b5ad6acc3158662aaad5402a80028000), c2163t⟩
theorem c2163tll_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163tll.values = true := by
  decide +kernel
theorem c2163tlr_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163tlr.values = true := by
  decide +kernel
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c2163tll c2163tlr (by decide +kernel) c2163tll_closed c2163tlr_closed
theorem c2163trl_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163trl.values = true := by
  decide +kernel
theorem c2163trr_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163trr.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769561870) c2163trl c2163trr (by decide +kernel) c2163trl_closed c2163trr_closed
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480288311977) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 1033013597
noncomputable def c2164tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff0c3fc03ff0c0fccfcc00ff0333f3333000cc033300f0c000300c0c33030cf0c03f30
noncomputable def c2164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd30c34cf0d300340ff133fc4cc0d333c4c0f1033c4cf31330c4c331003c4c3f1
noncomputable def c2164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2164tll c2164tlr
noncomputable def c2164trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0e0c03b300eccfcb30f2cf3cb3ff2ccccb3032cf0c8c3cd03334cccd33f373f32
noncomputable def c2164trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff303fcc3ff30cfcc3fcecff3b33f30cf3b30cecf3383f0e0cc3b330ecfc3b33ce
noncomputable def c2164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c2164trl c2164trr
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2164t⟩
theorem c2164tll_closed : every (GhostNGram.checkLocal c2164M c2164S 2) c2164tll.values = true := by
  decide +kernel
theorem c2164tlr_closed : every (GhostNGram.checkLocal c2164M c2164S 2) c2164tlr.values = true := by
  decide +kernel
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 2) c2164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2164tll c2164tlr (by decide +kernel) c2164tll_closed c2164tlr_closed
theorem c2164trl_closed : every (GhostNGram.checkLocal c2164M c2164S 2) c2164trl.values = true := by
  decide +kernel
theorem c2164trr_closed : every (GhostNGram.checkLocal c2164M c2164S 2) c2164trr.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 2) c2164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c2164trl c2164trr (by decide +kernel) c2164trl_closed c2164trr_closed
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 2) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 1033029597
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333400f103fc4c0cd033f00ffc000c00ff0303f0c031
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3fce00fcc33f30fcc8300e33f3730320ccc833ce
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 1033037597
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333400f103fc4c0cd033f00ffc000c00ff0303f0c031
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3f3300fcc33f30cf383fce33f3730320c0383333
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 1033069597
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff4cffd03fc4c03d303f4cffc300c4c0fc000c00ff003ff000f1
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30cfcf33f303fcf33ce0ff3b30ce0c03b300e0cf3b3fce
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 1033093597
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff103ff0c031003c43ff0000c033f003fc0c0fc
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30cf383fce0cfcf303230ff40ffd33ff4300e
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 1033109597
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd003c40ff1303f40ffc000c00ff0303f0c031
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc3fce0cfcc300ecc0c833f20ffc833ce
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 1033117597
noncomputable def c2170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400f103fc40ffc000c00ff0303f0c031
noncomputable def c2170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc33ce33ff730320c0383fce
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2170t⟩
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tl.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tr.values = true := by
  decide +kernel
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 1096973597
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cdffc700dcfc70f10fc4ff1c0c43fccff00fc00c003cc3f00f1
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c3cffce03cc3f3f338c0e333bfcdcf34fcd30c8fce
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 1096981597
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0340cdffc73f13fc400dc3c703103c70fc00c00fc00c43f1
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccfceff3b3f33338c323038fcd0f373cdff37cce
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 1096989597
noncomputable def c2173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c40fc00c00f0c3c30fc
noncomputable def c2173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340cdc33400dcfc4ff1ffc700d
noncomputable def c2173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2173tll c2173tlr
noncomputable def c2173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce30380cec338c323f37fcd00c800e
noncomputable def c2173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcffce0f3b3ce3f383f3
noncomputable def c2173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2173trl c2173trr
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2173t⟩
theorem c2173tll_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tll.values = true := by
  decide +kernel
theorem c2173tlr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tlr.values = true := by
  decide +kernel
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2173tll c2173tlr (by decide +kernel) c2173tll_closed c2173tlr_closed
theorem c2173trl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173trl.values = true := by
  decide +kernel
theorem c2173trr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173trr.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2173trl c2173trr (by decide +kernel) c2173trl_closed c2173trr_closed
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 1097013597
noncomputable def c2174tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffc333f0c3fccfcc00f300fcc0c0fc0ccc33c3000cc33030000c030300f0c33330
noncomputable def c2174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c3400cd33034cff130034c30d333c4c0f1033c4cf31330c4c331003c4c3f1
noncomputable def c2174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2174tll c2174tlr
noncomputable def c2174trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc8300ecf3cb3f32cc3cb33f2cf0c8cfcdcc0c8c3cd03334cccd03f373332
noncomputable def c2174trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff30cfcf33cecff3b33f3cc3383f0ecfc38330e0f03b3c0eccc3b3cce
noncomputable def c2174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c2174trl c2174trr
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2174t⟩
theorem c2174tll_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tll.values = true := by
  decide +kernel
theorem c2174tlr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tlr.values = true := by
  decide +kernel
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2174tll c2174tlr (by decide +kernel) c2174tll_closed c2174tlr_closed
theorem c2174trl_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174trl.values = true := by
  decide +kernel
theorem c2174trr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174trr.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c2174trl c2174trr (by decide +kernel) c2174trl_closed c2174trr_closed
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 1097029597
noncomputable def c2175tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3130cc4c3fc33ff0c031303f00cfc000c00cf0003f0ccfc
noncomputable def c2175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd03f34cf0d30334cccd30034cc0d003c403f103fc4c30d
noncomputable def c2175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2175tll c2175tlr
noncomputable def c2175trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f2cf3c80f320fccb3f32cf0c833320c0cb30320f0cb3332
noncomputable def c2175trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc3fce00fcc33f30c3383ccecffc8300e0f03833ce
noncomputable def c2175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2175trl c2175trr
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2175t⟩
theorem c2175tll_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tll.values = true := by
  decide +kernel
theorem c2175tlr_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tlr.values = true := by
  decide +kernel
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2175tll c2175tlr (by decide +kernel) c2175tll_closed c2175tlr_closed
theorem c2175trl_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175trl.values = true := by
  decide +kernel
theorem c2175trr_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175trr.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2175trl c2175trr (by decide +kernel) c2175trl_closed c2175trr_closed
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 1097037597
noncomputable def c2176tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff1333c4c3f1303c4cf31003c40cf1330c4cffc300c4ccfc000c0c0fc30ff0c331
noncomputable def c2176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccccb3f32cc0c80fcd33f373c3233334c0cd03334cf0d33034c30d00334c3cd
noncomputable def c2176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2176tll c2176tlr
noncomputable def c2176trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf33b33cecfc3b330e0fc3b30cecf03b300e0f03b3ff2cf3cb33f20c038330e
noncomputable def c2176trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff30cfcc3f33cfccf33f3ccccc03330cccc3c330c0cf3033cf0cc0f33
noncomputable def c2176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2176trl c2176trr
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2176t⟩
theorem c2176tll_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tll.values = true := by
  decide +kernel
theorem c2176tlr_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tlr.values = true := by
  decide +kernel
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2176tll c2176tlr (by decide +kernel) c2176tll_closed c2176tlr_closed
theorem c2176trl_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176trl.values = true := by
  decide +kernel
theorem c2176trr_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176trr.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2176trl c2176trr (by decide +kernel) c2176trl_closed c2176trr_closed
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 1097069597
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0ff7ff1cfc4ff1c0f40f1c3c70fc00c00fcc0c43f1
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3ff383f3cfccccef338c323ff7ffd3038fce
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 1097093597
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4c031003c43ff0000c033f003fc0c0fc
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc33ce0ff3b303230ff40ffd33ff4300e
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 1097101597
noncomputable def c2179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f70fd3fc43f1cfc7ff133c40f1c3c70fc00c00fcc0c7cf1
noncomputable def c2179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccfceff3b3f33338c0ef03bffdcff4ffd30cbcce
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2179t⟩
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  decide +kernel
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 1097109597
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f4c3fd03ff0c031000c00ff0303f000f1
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30cf383fce0cfcc3ff2cc0c833f203fc8300e
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 1097117597
noncomputable def c2181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc33f303fcc33cecc0c8300e0ff380ffd303f4c3fd003c40030303f0c03103fc4cffd
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2181t⟩
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181t.values = true := by
  decide +kernel
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 1160973597
noncomputable def c2182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f34c0cd00f3400f1c3ff0c03103fc703fc303f003fc003f0003003fc3003cc03f00ffc
noncomputable def c2182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff30cfcc0ff300fcc3fce303ccc3f30cf383ff20c03833f233f37303203fc80fce
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2182t⟩
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tl.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tr.values = true := by
  decide +kernel
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
