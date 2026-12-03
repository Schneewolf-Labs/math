import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def c756M : Machine 4 := unpackMachine4 6146305347
noncomputable def c756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc0004ccc03330cc0f303c0cf030c000000c03300fc0
noncomputable def c756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f230c833203cb30d00c8f010c073010c37032
noncomputable def c756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c756tll c756tlr
noncomputable def c756trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcf0f3fccc0f333cc333ccccc3300cf033f0ccf33
noncomputable def c756trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3f30f3c3cc0f003f00f0c3c0cf
noncomputable def c756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c756trl c756trr
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c756t⟩
theorem c756tll_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tll.values = true := by
  decide +kernel
theorem c756tlr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tlr.values = true := by
  decide +kernel
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c756tll c756tlr (by decide +kernel) c756tll_closed c756tlr_closed
theorem c756trl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756trl.values = true := by
  decide +kernel
theorem c756trr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756trr.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c756trl c756trr (by decide +kernel) c756trl_closed c756trr_closed
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 6146385347
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc8030100cf40f3d0ff0000cc0000030c00cf000001
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f33fcc300f0cc3cc0f3033c8c0330c0ccc3f3
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 2) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 2) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 2) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 9986257347
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c80f230cc30100000cc000400d
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 9986337347
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc04c010c0400100000ccc333001
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0f230cf03200f703d00c80f2
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 11272641347
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c800e30cc30100000cc0004032
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 11304641347
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc04c010c0400100000ccc333001
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03e30cf0f200cb03203c803e
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 15106257347
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3c8c3300c8f0130340f20c04001c0040cc0003c00c333301
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 15106337347
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3301c007c010c070cc0003c000330001
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cb0f230cc032fc04c3df0f7032
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 16386241347
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0f230cf032fc0403203cb301f004301000400003330ccc004f01
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 17666249347
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f0100070010c070cc33330c000000c00333ccc
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330fc0f2c3c8c33fc340320c3730d3c37c32
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 17666265347
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf01fc070010c073013333ccc00000ccc330001
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0f230cfc3300cbc32cc34f0dfc340f2
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 17666289347
noncomputable def c767tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cdac651934736a99464d2adaa651934001d19464d0002000992c00000000401cda800991cab6a00264700072651934
noncomputable def c767tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x736b195a4d2adaa656934001d195a4d00072656934001d69464d1cdada51934ab6b69464d1cdaa656934
noncomputable def c767tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944944904500) c767tlll c767tllr
noncomputable def c767tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x39a04cad540004a3273900012b49ce40000002201001d695a4d1cdada56934ab6b695a4d00000132711
noncomputable def c767tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c0025b2aada800038200080001629b56cad2b55039b28cad55b56ca32b55039b2b4ad55cda8000382
noncomputable def c767tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878646795093) c767tlrl c767tlrr
noncomputable def c767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944944924980) c767tll c767tlr
noncomputable def c767trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d6945b29cdac6516caab6b1945b2aadaa6516caab6a0025b2800726516ca736a9945b2800746516ca
noncomputable def c767trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d6959b29cdac6566caab6b1959b2aadaa6566caab6b6945b2800726566ca736a9959b2800746566ca
noncomputable def c767trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982893201098) c767trll c767trlr
noncomputable def c767trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x39b28cab1c0e68132ac76d5a04cab1c0e68000aa7ab6b6959b29b5380004830116000120db568000aa7
noncomputable def c767trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d5b2b4a36db56ca328db039b2b4a36db5681328db039b2b4ab1db56cad2ac7039a04ca36c0e6ca328db
noncomputable def c767trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878723340999) c767trrl c767trrr
noncomputable def c767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982893221578) c767trl c767trr
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982798534346) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1695a32b265695a528c80995a518ca299440048000), (unpackWindows 7 3 5 0x156d5cda800e6d5a07340020000), c767t⟩
theorem c767tlll_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlll.values = true := by
  decide +kernel
theorem c767tllr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tllr.values = true := by
  decide +kernel
theorem c767tll_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944944904500) c767tlll c767tllr (by decide +kernel) c767tlll_closed c767tllr_closed
theorem c767tlrl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlrl.values = true := by
  decide +kernel
theorem c767tlrr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlrr.values = true := by
  decide +kernel
theorem c767tlr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878646795093) c767tlrl c767tlrr (by decide +kernel) c767tlrl_closed c767tlrr_closed
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944944924980) c767tll c767tlr (by decide +kernel) c767tll_closed c767tlr_closed
theorem c767trll_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trll.values = true := by
  decide +kernel
theorem c767trlr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trlr.values = true := by
  decide +kernel
theorem c767trl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982893201098) c767trll c767trlr (by decide +kernel) c767trll_closed c767trlr_closed
theorem c767trrl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trrl.values = true := by
  decide +kernel
theorem c767trrr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trrr.values = true := by
  decide +kernel
theorem c767trr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878723340999) c767trrl c767trrr (by decide +kernel) c767trrl_closed c767trrr_closed
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982893221578) c767trl c767trr (by decide +kernel) c767trl_closed c767trr_closed
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982798534346) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 17666297347
noncomputable def c768tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcb733a4e9132dca693a44001d3a4e911cdcce93a44000800268b00072693a4400000000401cdc8009a1ccb720026871cdca693a44
noncomputable def c768tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcb733a6acd72dca69ab35001d3a6acd5cdcce9ab35000004d1c44007269ab357373ab4e9132dcead3a4400000008805cdca69ab35
noncomputable def c768tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1991064132) c768tlll c768tllr
noncomputable def c768tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6e5b49d35940e68134d656e5a04d35940e6d274d65000169d1ce400053567397373ab6acd72dceadab35000149d1ce40005b56739
noncomputable def c768tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x73720025b4b2dc80003820008000162800700096d2039b6d5b595b96db56d656e5b69d35940e6d356d656e5b4d5b595cdc8000382
noncomputable def c768tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61969223013) c768tlrl c768tlrr
noncomputable def c768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1991093045) c768tll c768tlr
noncomputable def c768trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1c9a6a3680076ad36d27373ab4db4b2dcead36d2001d3a4db49cdcce936d2001c9a4db49cdca6936d2cb729a4db4b2dcce936d2
noncomputable def c768trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x39a000329f2dceada8da6e4e000120c0458000483cb733a6a3680076ada8dacb729a6a3680074e9a8da73733a6a369cdceada8da
noncomputable def c768trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983375845594) c768trll c768trlr
noncomputable def c768trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6e5b6d5b33c0e6d356ccf6e5b4d5b33c0e6db56ccf6e5b49d333c0e6da74ccf039a04d333db968134ccf039b49d333db96da74ccf
noncomputable def c768trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b98db569eb03a34d5a7adb98d3569eb03a36d5a7ac0e8da749eb6e6204d27ac0e8d2749eb6e6349d27adb98da749eb
noncomputable def c768trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62412507627) c768trrl c768trrr
noncomputable def c768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1895825411239) c768trl c768trr
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3495163893458) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6ada9d349a6adab5356b4e949d009a6ad39d269a4c0048000), (unpackWindows 7 3 5 0x196e5cdc800e6e5a07340020000), c768t⟩
theorem c768tlll_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tlll.values = true := by
  decide +kernel
theorem c768tllr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tllr.values = true := by
  decide +kernel
theorem c768tll_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1991064132) c768tlll c768tllr (by decide +kernel) c768tlll_closed c768tllr_closed
theorem c768tlrl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tlrl.values = true := by
  decide +kernel
theorem c768tlrr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tlrr.values = true := by
  decide +kernel
theorem c768tlr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61969223013) c768tlrl c768tlrr (by decide +kernel) c768tlrl_closed c768tlrr_closed
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1991093045) c768tll c768tlr (by decide +kernel) c768tll_closed c768tlr_closed
theorem c768trll_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trll.values = true := by
  decide +kernel
theorem c768trlr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trlr.values = true := by
  decide +kernel
theorem c768trl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983375845594) c768trll c768trlr (by decide +kernel) c768trll_closed c768trlr_closed
theorem c768trrl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trrl.values = true := by
  decide +kernel
theorem c768trrr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trrr.values = true := by
  decide +kernel
theorem c768trr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62412507627) c768trrl c768trrr (by decide +kernel) c768trrl_closed c768trrr_closed
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1895825411239) c768trl c768trr (by decide +kernel) c768trl_closed c768trr_closed
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 2) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3495163893458) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 17666313347
noncomputable def c769tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x88048bda5efb540132f7bed508bdbdefb5400080026cb010c812fb54000000004000005b9310083760026c7004ca5efb54
noncomputable def c769tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x800096da83760000e08002000058a00096e4d6281068136e6d000004da04400825f6e650008f7db994045bdf6e6d
noncomputable def c769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 119939585) c769tll c769tlr
noncomputable def c769trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23edccaf0116000120c0003edc993041a000369c8bdbdf6af2013297dabc88bda5f6af20132f7dabc9bb38000483
noncomputable def c769trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17babdef7db266a97bdf6d7baa5ef7db266af7bdf6c99a812f7db0000fb7270c045bedcdcf866a0025f6d7ba812f7db
noncomputable def c769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2188233911) c769trl c769trr
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72076192498) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f6e3df64bec04dadc9bdef4bde04bc0048000), (unpackWindows 9 3 5 0x41bb22f6086404c8010041a022c0020000), c769t⟩
theorem c769tll_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tll.values = true := by
  decide +kernel
theorem c769tlr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tlr.values = true := by
  decide +kernel
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 119939585) c769tll c769tlr (by decide +kernel) c769tll_closed c769tlr_closed
theorem c769trl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769trl.values = true := by
  decide +kernel
theorem c769trr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769trr.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2188233911) c769trl c769trr (by decide +kernel) c769trl_closed c769trr_closed
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72076192498) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 17666329347
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc07ccc00040cc0000cc0f300ccc
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0cfc323cf7f3d00c80f2
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 17666345347
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0c0433d3cf7ccc00000cc3330001
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330ffcf2f0c80f233c8c33
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 17666369347
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33d0ccf4f33d00c07fccc00004033d0f333f0cc0333000cc000000cc03c330fccc
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfff33f0c0fc3033fc0cff03f3f3cbf0f2033c800f23c0cbf0323c3cbfcf2
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 18946305347
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc80c3200c04030d03c3433cc0ff3030cc0000000cc033300001
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3f3cfccfff30c0fc3f333c3ccf033033c830330ccccfcf3
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 18946385347
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc8030100cf40f3d0cf303fcc0000000cc0c3300001
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3ffcc303f0ccfcf0f3033c830333c0ccf3f3
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 22786257347
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203c8c330c0400d00000cc00040cd
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 22786337347
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01f004301cc0400100000ccc333001
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cb0f230cc03230f40fdc3f7032
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 2306241387
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330100c0433010c004cccc00007300130330ccc000330c0c000000c000033000ccc
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03c3333ccccf300fcc0ccccf20c0ccc0f2300c800f2033c80333
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 3589441387
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x13650002951011307b316489b00075410000000880400041e2201c26c001d506ca90007824226c783d8a00001e0f10000000000402caa00001000008001e09309b1e0f628
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e1203c2cfd36500f07cb54920000e0c00000f0793011203c2cfc89c1e0f4b2c270783d2c80021e0f48a0008000122aca9000048a4d9400028780448000383
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1341306883161) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e0783c0038000), (unpackWindows 10 3 5 0x309c1138c26c44daca926ca4e1202240020000), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1341306883161) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 3592641387
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cbc4a3473122f000259240000002201000128888048bc4a34731000800264b17862651a58000000004000002651100658800264730cb0000201
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x458132c47c39604cb11c0458000483000004ca24f0cb01328935e180002c9978726515d265880000e08002000058a0008994562ac438000483
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974611252809) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26499440048000), (unpackWindows 10 3 5 0x1cbc1178c32cbc3978661cb0116cb100020000), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974611252809) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 3595841387
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1172abb5857a5caaed61000128888048bc0009649d2f000259248bc2655730d2f09955cc30cb000991c000000004000002651100000800264b00000002201
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17a58132c575e1804cab6c0458000483000004ca24c0458132c4722f499556eb4bd26555ba00080001628002265158a5e180002c999638000483
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3353027281794) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2655026499440048000), (unpackWindows 10 3 5 0x34bd117ad2f045e30cb2f0c5e96022c0020000), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3353027281794) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 3605441387
noncomputable def c781tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x226d38518a00000002201226c78518a089c4e13824226c00518a089b3e146282270784e0900024e0f8242270004e0900003e0f100000000004000001e0f1000008001e09089c3e13824
noncomputable def c781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21e0f48a0008f83d228044c28cc59226d384d504044828cc590008000122889b0013541226c784d50489b3e0f541226c001d50489b1e0f541226d383d50489b3e13541
noncomputable def c781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69083649) c781tll c781tlr
noncomputable def c781trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d9409c29393654270a4e4d9403c29393654270a3e4d94000293936541f0a4e4d9507c28f889c4e144b24d9403c28f889c1e144b24d94000287889c00144b22270f8512c93650270a3e
noncomputable def c781trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4482707e3011309c1f8d38482709d34e1203c274d384c1f09d34e1309c274c0448270b3f011309c2cfc04480f0b3f000003c1e4c00041f0793011307c2cfd38480009d3
noncomputable def c781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829635) c781trl c781trr
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 618722442) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4e147c28785000a4e137c26784c009c27004e107c00784e0f7c1e783c0038000), (unpackWindows 5 3 5 0x1138226c02240020000), c781t⟩
theorem c781tll_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tll.values = true := by
  decide +kernel
theorem c781tlr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tlr.values = true := by
  decide +kernel
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69083649) c781tll c781tlr (by decide +kernel) c781tll_closed c781tlr_closed
theorem c781trl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781trl.values = true := by
  decide +kernel
theorem c781trr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781trr.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829635) c781trl c781trr (by decide +kernel) c781trl_closed c781trr_closed
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 618722442) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 3611841387
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8783d228002660f48a226d386550400041e2201226c001d504002000048a226d384e0d00024e19824226c004e0d0000660f100000000004000001e0f1000008001e0900000002201
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11209c336c044c270cdb4d9a09c274c044c330b3f4d9a000274d366c2709d300010cc1e4c0448000383000003c1e4d3650270a66226c0051aa889b4e146aa4d9509c299804480f0b3f
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1332782041630) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x138667098013866109c013800f0cc1e783c0038000), (unpackWindows 4 3 5 0x226c02240020000), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 2) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1332782041630) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 3627841387
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8bb0009641932a0000e0800041e220193240025906cc90009641b32a0026070002000982c00000000400000260f100932a00260700000002201
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d9804c255c0000130793011604c2cfd92601309575d980002a99953800048300080001628002260f58a64980002a980458000483
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3078015157122) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x260983c0048000), (unpackWindows 10 3 5 0x8bb5995932b664a4c92ecc6498022c0020000), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 2) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3078015157122) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 3640641387
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x11203c2cfc0448000383000003c1e4d36600009ce0008783d2293650000a9e4d98000275889b0007541226c00558a489b00136310000000880400000001000000783c400002000782400010788804002000048a
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e0783c0038000), (unpackWindows 4 3 5 0x226c02240020000), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 2) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 4866241387
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032003c8000100c040032303300ccc000000cc000330cccc
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f33330c03f300fcc0cc0333033c8ccf20c0cc3333
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 2) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 6146305387
noncomputable def c786tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc0004ccc03330cc0f303c0cf030c000000c03300fc0
noncomputable def c786tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f230c833203cb30d00c8f010c073010c37032
noncomputable def c786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c786tll c786tlr
noncomputable def c786trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcf0f3fccc0f333cc333ccccc3300cf033f0ccf33
noncomputable def c786trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3f30f3c3cc0f003f00f0c3c0cf
noncomputable def c786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c786trl c786trr
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c786t⟩
theorem c786tll_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tll.values = true := by
  decide +kernel
theorem c786tlr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tlr.values = true := by
  decide +kernel
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c786tll c786tlr (by decide +kernel) c786tll_closed c786tlr_closed
theorem c786trl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786trl.values = true := by
  decide +kernel
theorem c786trr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786trr.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c786trl c786trr (by decide +kernel) c786trl_closed c786trr_closed
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 6146385387
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3d000c8000100c04033d0cf003fc00000030c00330000cc
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cc3f333fcc300f00cccc0f3033c8c0330c0ccccf3
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 2) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 9986257387
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c330f0c0cc00f2033c803330303403010003400cc000000cc0000040032
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 2) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 9986337387
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3d000f4c03d0cc07300100c073301000040ccc3333000cc000000cc0303303001
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcc03c330fccccc03330cccc300f0c0cc0cf2333c800f2000c8c032303cb3033
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 11272641387
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c330f0c0cc000e030380333003c80301000c800cc000000cc0000040cf2
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 2) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 11304641387
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf2000c8c0320cc07300100c073301000040ccc3333000cc000000cc0303303001
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcc03c330fccccc03330cccc300f0c0cc0c3e330f8003e033c8ccf2300fb3033
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 11307841387
noncomputable def c792tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30100c8fccff300013333ccc00000c003303cc
noncomputable def c792tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff200fbcf20fc8ff2fcc80f2f0c83323cc8cf2
noncomputable def c792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c792tll c792tlr
noncomputable def c792trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc3333ccff33fcf8c33f0f833e3cfbc33
noncomputable def c792trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf0c3cf0fffccc0ff03ff0f
noncomputable def c792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c792trl c792trr
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c792t⟩
theorem c792tll_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tll.values = true := by
  decide +kernel
theorem c792tlr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tlr.values = true := by
  decide +kernel
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c792tll c792tlr (by decide +kernel) c792tll_closed c792tlr_closed
theorem c792trl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792trl.values = true := by
  decide +kernel
theorem c792trr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792trr.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c792trl c792trr (by decide +kernel) c792trl_closed c792trr_closed
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 16392641387
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cbcca3473122f200259240000002201000128888048bcca34731000800264b17962651a58000000004000002651100658800264732cb0000201
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x458132cc7cb9604cb31c0458000483000004ca24f2cb01328935e580002c9979726515d265880000e08002000058a0008994562ac438000483
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974745470537) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26499440048000), (unpackWindows 10 3 5 0x1cbc9179cb2cbcb979665cb0116cb100020000), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974745470537) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 16408641387
noncomputable def c794tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x12ae01dad95c000046b651e542276e0000795c012ae000ed95c000040000792400000000001000000001e511000000094791100000043b651e54
noncomputable def c794tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3ca22201000896b651e6c00000000022012276e6b5ad95c012ae3b5ad95c2276e3b5ad95c012ae6b5ad95c0008901e51e6c
noncomputable def c794tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 606303384426844) c794tlll c794tllr
noncomputable def c794tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x9501e515710113b6b6587290113b000075490113b3b6587290113b000187290009501e58729000953b658729000956b658729
noncomputable def c794tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x12aa000f2c46000049479148a2276a00000c1e000040000048a0113b3b651571000956b6515710113b6b6515710000401e5148a
noncomputable def c794tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 640946607473) c794tlrl c794tlrr
noncomputable def c794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2401378817) c794tll c794tlr
noncomputable def c794trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2276e01db2be22276e00000be2012ae000f2be2012ae01db2be2012aa6b5b2c462276a01db2c46012aa3b5b2c462276a3b5b2c462276a6b5b2c46
noncomputable def c794trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x43ca3caa700000000f2893000006ca3c89300089000003832276e3b5b2be2012ae6b5b2be22276e6b5b2be24edd700000383
noncomputable def c794trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 20539529440226) c794trll c794trlr
noncomputable def c794trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x896ca3cdc70113b6b5b28bb00089000f2dc70113b3b5b28bb0113b000f28bb0009501db28bb000953b5b28bb000956b5b28bb
noncomputable def c794trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4edd76b5ad6cb4edd73b5ad6cb255d76b5ad6cb4edd701dad6cb255d7000ed6cb4edd7000ed6cb255d701dad6cb255d73b5ad6cb
noncomputable def c794trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 657331859781323) c794trrl c794trrr
noncomputable def c794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 19002542759) c794trl c794trr
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 20521384881222) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x6ca3c6b5b23b5b201db2000f2947916b6513b65101e516b5ad3b5ad01dad000ed0000700000), (unpackWindows 7 4 5 0x113b000952276e012ae000890000400000), c794t⟩
theorem c794tlll_closed : every (GhostNGram.checkLocal c794M c794S 3) c794tlll.values = true := by
  decide +kernel
theorem c794tllr_closed : every (GhostNGram.checkLocal c794M c794S 3) c794tllr.values = true := by
  decide +kernel
theorem c794tll_closed : every (GhostNGram.checkLocal c794M c794S 3) c794tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 606303384426844) c794tlll c794tllr (by decide +kernel) c794tlll_closed c794tllr_closed
theorem c794tlrl_closed : every (GhostNGram.checkLocal c794M c794S 3) c794tlrl.values = true := by
  decide +kernel
theorem c794tlrr_closed : every (GhostNGram.checkLocal c794M c794S 3) c794tlrr.values = true := by
  decide +kernel
theorem c794tlr_closed : every (GhostNGram.checkLocal c794M c794S 3) c794tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 640946607473) c794tlrl c794tlrr (by decide +kernel) c794tlrl_closed c794tlrr_closed
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 3) c794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2401378817) c794tll c794tlr (by decide +kernel) c794tll_closed c794tlr_closed
theorem c794trll_closed : every (GhostNGram.checkLocal c794M c794S 3) c794trll.values = true := by
  decide +kernel
theorem c794trlr_closed : every (GhostNGram.checkLocal c794M c794S 3) c794trlr.values = true := by
  decide +kernel
theorem c794trl_closed : every (GhostNGram.checkLocal c794M c794S 3) c794trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 20539529440226) c794trll c794trlr (by decide +kernel) c794trll_closed c794trlr_closed
theorem c794trrl_closed : every (GhostNGram.checkLocal c794M c794S 3) c794trrl.values = true := by
  decide +kernel
theorem c794trrr_closed : every (GhostNGram.checkLocal c794M c794S 3) c794trrr.values = true := by
  decide +kernel
theorem c794trr_closed : every (GhostNGram.checkLocal c794M c794S 3) c794trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 657331859781323) c794trrl c794trrr (by decide +kernel) c794trrl_closed c794trrr_closed
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 3) c794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 19002542759) c794trl c794trr (by decide +kernel) c794trl_closed c794trr_closed
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 3) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 20521384881222) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 16411841387
noncomputable def c795tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x13c3303ccc3f333c0cc000000cc00033030cc
noncomputable def c795tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c80032f00c83cc100c0430c13c304fcc1
noncomputable def c795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61441) c795tll c795tlr
noncomputable def c795trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033f0038c30ef0c380cf20f0c8fc32003c8c00e
noncomputable def c795trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc303f00cfcf3333c0cff03300ccff333
noncomputable def c795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c795trl c795trr
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3f00), c795t⟩
theorem c795tll_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tll.values = true := by
  decide +kernel
theorem c795tlr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tlr.values = true := by
  decide +kernel
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61441) c795tll c795tlr (by decide +kernel) c795tll_closed c795tlr_closed
theorem c795trl_closed : every (GhostNGram.checkLocal c795M c795S 2) c795trl.values = true := by
  decide +kernel
theorem c795trr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795trr.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c795trl c795trr (by decide +kernel) c795trl_closed c795trr_closed
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 2) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 16415041387
noncomputable def c796tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x39a220101120936d50044ca4db54000000088040020007724000000004000001dcd1000000db344000024a4db44
noncomputable def c796tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8db35228002000048a00087735228048ca4d559226a001d4e4048824d559226a093556489aca4d559
noncomputable def c796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93987329) c796tll c796tlr
noncomputable def c796trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b9a4d3554a5293601120000e0d35502529362454004a4d935500129362454094a4d89154a52936
noncomputable def c796trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11326daadc89aca526ab011203baadc89a82526ab000926da29c89a80126ab01220949aac048ca526ab
noncomputable def c796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77293203) c796trl c796trr
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328487074078) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x126da5290252002403b9b66ca4d049a77340038000), (unpackWindows 5 3 5 0x1135012202240020000), c796t⟩
theorem c796tll_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tll.values = true := by
  decide +kernel
theorem c796tlr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tlr.values = true := by
  decide +kernel
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93987329) c796tll c796tlr (by decide +kernel) c796tll_closed c796tlr_closed
theorem c796trl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796trl.values = true := by
  decide +kernel
theorem c796trr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796trr.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77293203) c796trl c796trr (by decide +kernel) c796trl_closed c796trr_closed
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328487074078) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 16424641387
noncomputable def c797tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf330ccccf33303ccc30333c0cc000000cc0003300ccc
noncomputable def c797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc13c3043cc1cf30430c1cc004f00100c0730c1
noncomputable def c797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c797tll c797tlr
noncomputable def c797trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033f00f8c33ef0cf80cf2300cbc032003c8c03e
noncomputable def c797trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00cfcc33ff0cfcf33300ccc3333ccccc303f
noncomputable def c797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c797trl c797trr
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c797t⟩
theorem c797tll_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tll.values = true := by
  decide +kernel
theorem c797tlr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tlr.values = true := by
  decide +kernel
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c797tll c797tlr (by decide +kernel) c797tll_closed c797tlr_closed
theorem c797trl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797trl.values = true := by
  decide +kernel
theorem c797trr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797trr.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c797trl c797trr (by decide +kernel) c797trl_closed c797trr_closed
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 2) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 16427841387
noncomputable def c798tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ccc3f333cccc03330cccc0f333c0cc0c33000cc000000cc03033330cc
noncomputable def c798tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcc1000cb3cc1fc3043cc13f30430c1cc307f00100004f00100c04f0c1
noncomputable def c798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c798tll c798tlr
noncomputable def c798trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03300ccc303330cfbc33ecc0cf3cf2300fb30f2cc0c800f2033cbc03e
noncomputable def c798trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33ff0cfc333fcccfcf03f00cfff333cccccf3330c0fcc33f
noncomputable def c798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c798trl c798trr
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c798t⟩
theorem c798tll_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tll.values = true := by
  decide +kernel
theorem c798tlr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tlr.values = true := by
  decide +kernel
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c798tll c798tlr (by decide +kernel) c798tll_closed c798tlr_closed
theorem c798trl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798trl.values = true := by
  decide +kernel
theorem c798trr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798trr.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c798trl c798trr (by decide +kernel) c798trl_closed c798trr_closed
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 2) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 16431041387
noncomputable def c799tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x139535ada5c01127a3f5913951dada5c4e5403b69709351dada5c24d4d6b6970002368fd4c4e54001e9700003f4f100000000004000001e0f1000008001e09093500eda5c
noncomputable def c799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8fd3d2293950000b9e2272da3d5a4002000048a0008783d2280499e8f56922727a3d5a400069e22010000000880400041e22012272001d504049b68f569
noncomputable def c799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18445040996) c799tll c799tlr
noncomputable def c799trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x227203d1eac0499db47ab000003c1e4c00051fa793000947ea69d39535b4bbe01120000e0d3951db4bbe4e5403d2ef89351db4bbe24d4d6d2efb2ab8000383
noncomputable def c799trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9aaed6b5b4f2abb5ad6d3caae03b5b4e6ab9dad6d3caae76b5b4e6ab80076d3caae001db4c04480f0cbf0126d6d1eac89cb5b47ab011347eb2fe6ab80ed6d3
noncomputable def c799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591797110699) c799trl c799trr
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 632703372222) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x28fd35b43b6803d00783f4f6d1e7a3cf07b5ad3b5a03b40038000), (unpackWindows 7 3 5 0x44e4049a72a24d402240020000), c799t⟩
theorem c799tll_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tll.values = true := by
  decide +kernel
theorem c799tlr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tlr.values = true := by
  decide +kernel
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18445040996) c799tll c799tlr (by decide +kernel) c799tll_closed c799tlr_closed
theorem c799trl_closed : every (GhostNGram.checkLocal c799M c799S 2) c799trl.values = true := by
  decide +kernel
theorem c799trr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799trr.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591797110699) c799trl c799trr (by decide +kernel) c799trl_closed c799trr_closed
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 2) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 632703372222) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 16440641387
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcc1000c8f0c100c0430c10f3043ccc0000400cc000000cc0f0330f001
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f0ccfcf333cc0cc03330c0fcc33ef0cf8c03e003c80cf2f00f83033
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3f00), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 2) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 16443841387
noncomputable def c801tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc007fccc00004f001f03303ccc000000cc000330fccc
noncomputable def c801tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c80032f00c800f20f304fcc10c304f0c1fc307fcc1
noncomputable def c801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c801tll c801tlr
noncomputable def c801trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cfc03e30cfbc33e3f3cbfcf2fc3c80cf20f3c8c03e
noncomputable def c801trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfc033f0ccfcf33f0c0fcf03f00cccf333fcccff03f
noncomputable def c801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c801trl c801trr
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c801t⟩
theorem c801tll_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tll.values = true := by
  decide +kernel
theorem c801tlr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tlr.values = true := by
  decide +kernel
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c801tll c801tlr (by decide +kernel) c801tll_closed c801tlr_closed
theorem c801trl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801trl.values = true := by
  decide +kernel
theorem c801trr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801trr.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c801trl c801trr (by decide +kernel) c801trl_closed c801trr_closed
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 16447041387
noncomputable def c802tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc304f0c13c0043fcc0000403010cf303ccc00f3000cc000000cc0f03300fcc
noncomputable def c802tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33ef0cf8c03e003c80cf2f00f8ffc1000c8f3c13f30433c10ff07c032
noncomputable def c802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c802tll c802tlr
noncomputable def c802trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3333cccc303333ffbcffecc0cfccfe30ffbc0fef3cf8c0fe333fbc3fe
noncomputable def c802trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f0fcfc033f3ffcc303f0ccfc33f33cfcc3cf30c3ccf0f33f3cc3ff3
noncomputable def c802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c802trl c802trr
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3f00), c802t⟩
theorem c802tll_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tll.values = true := by
  decide +kernel
theorem c802tlr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tlr.values = true := by
  decide +kernel
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c802tll c802tlr (by decide +kernel) c802tll_closed c802tlr_closed
theorem c802trl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trl.values = true := by
  decide +kernel
theorem c802trr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trr.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c802trl c802trr (by decide +kernel) c802trl_closed c802trr_closed
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 2) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part014
