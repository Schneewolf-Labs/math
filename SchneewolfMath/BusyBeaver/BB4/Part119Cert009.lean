import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c755M : Machine 4 := unpackMachine4 10731433217
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc10c33433f00ffc00c010fcc030f0000c0f0300ccc03cf0
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c003e00c0c0f03030c8033200f340fcd0c0c80f32
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 10795433217
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30300c3c3032030c8003e0030430cd000c0f0300ccc00ccd
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 2) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 10859433217
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3340ccd3ffc0fcf03cfc000c13fcc0f3300fcc0fc30000c0f0300ccc0f0f0
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f0300c0c3e0000c03030fcc83c320ccc830320cf343fcd030c8003e
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 2) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 2) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 2) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 10987433217
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0cfc03ff00030430f0000c0f0300ccc03cf0
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c033303ccc0c3200f340fcd0c0c8003e
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 2) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 11179433217
noncomputable def c759tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3f0f03f3c3fcf00ccc03f30000c0f030fc0c0f0f0
noncomputable def c759tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3433cd3cf343fcd0c334f0cd3ffc3fff0003040ccd
noncomputable def c759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c759tll c759tlr
noncomputable def c759trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f8003e0c0f80c3e3ccc83f323c0c80c320ccc8ff32
noncomputable def c759trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f3cc3c0f0f0fc3c030f0c3cc3cf33c03c330f
noncomputable def c759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c759trl c759trr
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c759t⟩
theorem c759tll_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tll.values = true := by
  decide +kernel
theorem c759tlr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tlr.values = true := by
  decide +kernel
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c759tll c759tlr (by decide +kernel) c759tll_closed c759tlr_closed
theorem c759trl_closed : every (GhostNGram.checkLocal c759M c759S 2) c759trl.values = true := by
  decide +kernel
theorem c759trr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759trr.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c759trl c759trr (by decide +kernel) c759trl_closed c759trr_closed
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 2) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 11499433217
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc030f033cc003e00ccc03f30c0c830cd033343330000c0f030003040c32
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 2) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 11947433217
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc10c334fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c003e030f80c030f0c833320cf343fcd0c0c83f32
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 2) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 12011433217
noncomputable def c762tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c0f3300fcc0ff300f0c0fc30000c030303c0c03330
noncomputable def c762tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33400010300400c13cfc03ff00f3c0fcf00cfc0fff0
noncomputable def c762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c762tll c762tlr
noncomputable def c762trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c800320c0c80c320cf340fcd033343ccd00f343fcd
noncomputable def c762trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c030303c0c030f000f80c3e0ccc80f320fcc80c03
noncomputable def c762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c762trl c762trr
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c762t⟩
theorem c762tll_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tll.values = true := by
  decide +kernel
theorem c762tlr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tlr.values = true := by
  decide +kernel
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c762tll c762tlr (by decide +kernel) c762tll_closed c762tlr_closed
theorem c762trl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762trl.values = true := by
  decide +kernel
theorem c762trr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762trr.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c762trl c762trr (by decide +kernel) c762trl_closed c762trr_closed
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 2) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 12075433217
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33400c100334f3f03c3c0fcf03ffc03f300ccc0f3300f0c000300c0c0f0303f0c0ff30
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f00c0c030f030f83f32000f80c030f0c83032030c83fcd0f33433cd000c83332
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 2) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 2) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 2) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 12395433217
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c0c3300c3c3f320c0c83332000f833cd0030430cd3cfc000303c0c0f0f03ffc03fcd
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 2) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 12587433217
noncomputable def c765tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x133bb5d56b84cef5755ae133bbaad6b84ceed6b5ae133bd5ad6b84cee3755ae133b80036b84cee01b5ae00003a0b1800000000060089380001800001082c60133b8dad6b8
noncomputable def c765tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x899baad75d22663755d74899b5ad75d226601b5d748998dad75d226756b5d7400000032010001058c80533bd5aeac04cee36bab0133bb5aeac04ceeeabab00044800371d
noncomputable def c765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321642420928) c765tll c765tlr
noncomputable def c765trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x899b5aebc2226756baf08899806ebc2011357426b8044ba109ae226636baf08002420b48e011237426b8002000048e22675755d7404480003820008e82d238044b5d09ae
noncomputable def c765trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11356ba13c044baae84f0009574209c0448dae84f0112d6ba13c0003a10593000801ba09c899d5d0bc222663742f08899b5d0bc20000374164c00235d0827
noncomputable def c765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591022189506) c765trl c765trr
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591017105245) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x55d56baa3755d0855d06ba03741d5755ae6b5c36b80373aadab5ad6b46d6806d8416e82c0018000), (unpackWindows 4 3 5 0x226602240020000), c765t⟩
theorem c765tll_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tll.values = true := by
  decide +kernel
theorem c765tlr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tlr.values = true := by
  decide +kernel
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321642420928) c765tll c765tlr (by decide +kernel) c765tll_closed c765tlr_closed
theorem c765trl_closed : every (GhostNGram.checkLocal c765M c765S 2) c765trl.values = true := by
  decide +kernel
theorem c765trr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765trr.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591022189506) c765trl c765trr (by decide +kernel) c765trl_closed c765trr_closed
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 2) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591017105245) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 12651433217
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc10c334fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c003e030f80c330f0c833320cf343fcd0c0c83f32
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 2) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 14187433217
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcd0f34fcd33340c10f07ccd3fc3cf00fc00f000c3c3033c3ff0
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0c0cffefff833ff3f80fe33f8c3ef0c803ef0f83fe
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 14251433217
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff34c320f34ccdf334fcd0304ff0ffc0cf000c3c30f3c03c1
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3033ffbffe0cfccfef3fbc3e00f8c3e03f83fe
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 14507433217
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc000c10cfc0f3f00ffc0ff300c3c00c30000c0f0303f0c03cf0
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f000f80c3e03c0c30320f0c80fcd0f33403cd0ff343f32
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 14571433217
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f000f80f030c0c803cd03f340f32003043ff00300430f0000c0f0300cfc030cd
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 14635433217
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc030303c0c0c3200f343032000f830cd0f3c000c10fcc000303c0c033300c3c00ccd
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 14891433217
noncomputable def c772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1ffc00c1c307cf000c3c3033c0ff0
noncomputable def c772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cf34fcdff37ccd3f07fc133343cd
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c772tll c772tlr
noncomputable def c772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfecffbc3e00fb03e30fb0fe
noncomputable def c772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfff330ccf3333ccc33f
noncomputable def c772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c772trl c772trr
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c772t⟩
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tll.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tlr.values = true := by
  decide +kernel
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772trl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772trl.values = true := by
  decide +kernel
theorem c772trr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772trr.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c772trl c772trr (by decide +kernel) c772trl_closed c772trr_closed
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 15339433217
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc033f033cc003e03ccc03f300f3400c10c33430f0000c0f0300f3c03032
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 15403433217
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfcc3200fb03ec304cc100c3c300304ccd
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 16683433237
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc304cc1f307c0c00c3030f0c00c1
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfc03e30c8cf2f3cb03e
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 16683433337
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0cfcccd30c8cf23033c0c00c3c3000300c1
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 16683433357
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcc3233c803e0304c0d00c3c30f030ccd
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 16683433377
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ef3c803ef0fbc32f334c320304030f0c3c0c3334cf2
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 16683433397
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ff3c803ef0ffc32f334c320304030f0c3c0c3334cf2
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 16683433437
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc03e33cbcf20cfcccdf337c3c00c3c300304c32
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 16683433477
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f00f8cf2f3c833f30c8ccdf337c3c00c3c300307c32
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 16683433537
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32f334c320f07ffc0304ccd0ff0cfcf3f03f000c3c30f0f0ffc
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f3ffbcfe0ffbffe03f8c3ef0fbff2f3c8ff200f8cfe
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 16683433557
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30c8cf200f80c100c3c30f0f0ccd
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 16683433577
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd30c80c100c3c30f0f0ccd
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccfef3c803ef0fbcfe
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 16683433597
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd30c80c100c3c30f0f0ccd
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33fc33ff3c803ef0f8f3f
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 18091433217
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333700d03370cdc0040c100c0c30f0c30c1
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3c0ccc30cfc30330c803e300f303
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 18155433217
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfc03ec0f8cc3c304ccd00c3c300304c32
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 18411433217
noncomputable def c788tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c03cf00fcc0ff300c3c0fc300ccc0f030000c030300f0c0f330
noncomputable def c788tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd0c33400c100c340f0d3ffc000010cfc0f3f00ffc00c01
noncomputable def c788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c788tll c788tlr
noncomputable def c788trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc80f32030c83c3200cc83fcd000c833cd0f33403cd03f343032
noncomputable def c788trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc3cc30cf0c3fc300c0c0f03000f80c3e0300c30c3
noncomputable def c788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c788trl c788trr
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c788t⟩
theorem c788tll_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tll.values = true := by
  decide +kernel
theorem c788tlr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tlr.values = true := by
  decide +kernel
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c788tll c788tlr (by decide +kernel) c788tll_closed c788tlr_closed
theorem c788trl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788trl.values = true := by
  decide +kernel
theorem c788trr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788trr.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c788trl c788trr (by decide +kernel) c788trl_closed c788trr_closed
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 2) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 18731433217
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32f337032c337c0d0334ccd33040c1c307c3000c0c30f007cc1
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cfcc3ff0ff33f33ccf33fccc333c0fbc33cccfcf3
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 18795433217
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff3cfc3e33cc33ff0cbccd30c80c100c3c30333403e
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 19115433217
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e30cbc3200f8ccd00c3c300307ccd
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff3cc33f3cffffef3f83fe3ff8cf3
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 20523433237
noncomputable def c792tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x5d98bcbe99b2c0000000e9979000004cbe99b2c2598bcbe99b2c5f6680000018022fb30000040c000000000018001167000001809b167000001805afb30000040c
noncomputable def c792tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x22fb300003621000001d32f2010008b00003a1decd8b00003a1d00096a65f4d64b3176a65f4d645afb300e997b0012da1d32f8d062eda1d32f8d00000000003201
noncomputable def c792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 615395814381488) c792tll c792tlr
noncomputable def c792trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2598b00e995be000040000058e5f66c0000058e0000400e995beb3176a65f16690008b000003820117d1d32fa4d62d7d1d32fa4d00096a65f1669ecd8b00000382
noncomputable def c792trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xb316ba65f4cf70000400074caf5f66c00074caf0008ba65f4cf762d7d000039d20008b00074ee6012cc1d32f5c662ecc1d32f5c60117d000039d2b316b00074ee6
noncomputable def c792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1646565922543038) c792trl c792trr
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1600558217573921) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0xe99a65f4000741d32f0000300000), (unpackWindows 16 4 5 0x62d7d0117db3176000965afb322fb362ecc012cc5f66c5d98b2598becd8bb316b0008b0000400000), c792t⟩
theorem c792tll_closed : every (GhostNGram.checkLocal c792M c792S 3) c792tll.values = true := by
  decide +kernel
theorem c792tlr_closed : every (GhostNGram.checkLocal c792M c792S 3) c792tlr.values = true := by
  decide +kernel
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 3) c792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 615395814381488) c792tll c792tlr (by decide +kernel) c792tll_closed c792tlr_closed
theorem c792trl_closed : every (GhostNGram.checkLocal c792M c792S 3) c792trl.values = true := by
  decide +kernel
theorem c792trr_closed : every (GhostNGram.checkLocal c792M c792S 3) c792trr.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 3) c792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1646565922543038) c792trl c792trr (by decide +kernel) c792trl_closed c792trr_closed
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 3) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1600558217573921) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 20523433337
noncomputable def c793tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c33ff00030c0cfcc00f000c3c300cc3cf0
noncomputable def c793tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff343c13337ccdf333fccfc300cc33300c1
noncomputable def c793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c793tll c793tlr
noncomputable def c793trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cfbff200f8c3e33cbcf2f0c8f32fcc8ff2
noncomputable def c793trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3ff3f83fefcf80fe33f8ffe
noncomputable def c793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c793trl c793trr
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c793t⟩
theorem c793tll_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tll.values = true := by
  decide +kernel
theorem c793tlr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tlr.values = true := by
  decide +kernel
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c793tll c793tlr (by decide +kernel) c793tll_closed c793tlr_closed
theorem c793trl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793trl.values = true := by
  decide +kernel
theorem c793trr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793trr.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c793trl c793trr (by decide +kernel) c793trl_closed c793trr_closed
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 20523433397
noncomputable def c794tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5f5a8d6b5517d68008d545f5a046b5500000e59790000000006008b380001805f62000103000056d9790
noncomputable def c794tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1160000e080005b2f2010116000e474000000320101160456dd0045a355b740117ad56dd00004b2f201
noncomputable def c794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1638239939924) c794tll c794tlr
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22fa0022b1c8bea35aab722fbad6aadc0026ab6caf000801cb2bc00222b6caf22fa046aadc045a2b6ee622fbad55b680458072ee622fa0455b680020e595be00095b656f88be80038ca22fa8d55b68045eab6ee6
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872334) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x35ad235a02355b6472ceab6456dad551aa811500e400200018000), (unpackWindows 4 3 5 0x22fa022c0020000), c794t⟩
theorem c794tll_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tll.values = true := by
  decide +kernel
theorem c794tlr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tlr.values = true := by
  decide +kernel
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1638239939924) c794tll c794tlr (by decide +kernel) c794tll_closed c794tlr_closed
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872334) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 20523433437
noncomputable def c795tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c795tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbccd3f37fcd03043c133f3cfcfff0ccd
noncomputable def c795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c795tll c795tlr
noncomputable def c795trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3ef3c8ff23ccbf3233cbff2
noncomputable def c795trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3ff3f83fefcf80fe33f8ffe
noncomputable def c795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c795trl c795trr
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795tll_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tll.values = true := by
  decide +kernel
theorem c795tlr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tlr.values = true := by
  decide +kernel
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c795tll c795tlr (by decide +kernel) c795tll_closed c795tlr_closed
theorem c795trl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trl.values = true := by
  decide +kernel
theorem c795trr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trr.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c795trl c795trr (by decide +kernel) c795trl_closed c795trr_closed
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 20523433477
noncomputable def c796tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c796tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323f37fcd30c8ccdfff00c10f07ccd
noncomputable def c796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c796tll c796tlr
noncomputable def c796trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf8c3ef0f833e3fcbff2fcc8cf2f3c803e
noncomputable def c796trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cfc3fe03f8cfef3f8ffe
noncomputable def c796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c796trl c796trr
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c796t⟩
theorem c796tll_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tll.values = true := by
  decide +kernel
theorem c796tlr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tlr.values = true := by
  decide +kernel
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c796tll c796tlr (by decide +kernel) c796tll_closed c796tlr_closed
theorem c796trl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796trl.values = true := by
  decide +kernel
theorem c796trr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796trr.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c796trl c796trr (by decide +kernel) c796trl_closed c796trr_closed
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 20523433537
noncomputable def c797tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f3ff0f0f3f3c03c3cf000c3c30fcc03f0
noncomputable def c797tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbccd3f37fcd03043c10ff0ffcfff0ccd
noncomputable def c797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c797tll c797tlr
noncomputable def c797trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3ef3c8ff23ccbf3233cbff2
noncomputable def c797trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3ff3f83fefcf80fe33f8ffe
noncomputable def c797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c797trl c797trr
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797tll_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tll.values = true := by
  decide +kernel
theorem c797tlr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tlr.values = true := by
  decide +kernel
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c797tll c797tlr (by decide +kernel) c797tll_closed c797tlr_closed
theorem c797trl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797trl.values = true := by
  decide +kernel
theorem c797trr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797trr.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c797trl c797trr (by decide +kernel) c797trl_closed c797trr_closed
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 20523433557
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd3c3340cfc0030403c1033c3f03c000c0f030fc0c3f33c
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0ccfc333e003f80cfe3f3c8003e0c0c8f0323c3c8303e
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 2) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 20523433577
noncomputable def c799tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c799tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8fcdff34c320f04ccd3ff3ffc0307ccd
noncomputable def c799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c799tll c799tlr
noncomputable def c799trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3e0fc8ff2fcc8cf2f3cbff2
noncomputable def c799trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3ff3f83fefcf80fe33f8ffe
noncomputable def c799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c799trl c799trr
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c799t⟩
theorem c799tll_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tll.values = true := by
  decide +kernel
theorem c799tlr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tlr.values = true := by
  decide +kernel
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c799tll c799tlr (by decide +kernel) c799tll_closed c799tlr_closed
theorem c799trl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799trl.values = true := by
  decide +kernel
theorem c799trr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799trr.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c799trl c799trr (by decide +kernel) c799trl_closed c799trr_closed
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 20523433597
noncomputable def c800tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19be5e400000e5979000015be5e417b8800048c000000006008b38000180db4e0000601bb8800048c
noncomputable def c800tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6edb5be6fb0045d6f9bec5edb5be6fb17b68e59bec5eda04d6fb1bb68135bec01163966fb1bb68e59bec
noncomputable def c800tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657532908) c800tlll c800tllr
noncomputable def c800tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6eda000e474045800391d5eda000e4740004b2f2015edb9be6fb1bb6e6f9bec0000000c8040005f2f201
noncomputable def c800tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdb76000e32800266f95be22f6000e3280020e595be6eda0000e08002000058edb760001a9800256f95be
noncomputable def c800tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265090) c800tlrl c800tlrr
noncomputable def c800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18764241900) c800tll c800tlr
noncomputable def c800trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22f79be5b788bdd6f96dedb775be5b788bd8e596de6eda00277588bd81356dedb7604d5b7b6dd8e596de
noncomputable def c800trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5edb2cdf799bb6a6b7de601172cdf798045a6b7de6011601cb7997b68072de66eda01cb7997b6a6b7de6
noncomputable def c800trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3770418173662) c800trll c800trlr
noncomputable def c800trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22f601cb2dc0024b37caf00097cdf2bc0020072caf01177cdf7997b6df37de66edb7cdf79800226b7caf
noncomputable def c800trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdb760026b1f6dddf37cb722f60026b1f6ddcb37cb722f69adf2df6dda6b7cb722f72cdf2dc8bddf37cb7
noncomputable def c800trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3770310667447) c800trrl c800trrr
noncomputable def c800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1904494214630) c800trl c800trr
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1629537476054) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19be6b7c8e59be6f2cdd35b813500e400240018000), (unpackWindows 7 3 5 0x1b6ec8bdb76d5eda022c0020000), c800t⟩
theorem c800tlll_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tlll.values = true := by
  decide +kernel
theorem c800tllr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tllr.values = true := by
  decide +kernel
theorem c800tll_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657532908) c800tlll c800tllr (by decide +kernel) c800tlll_closed c800tllr_closed
theorem c800tlrl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tlrl.values = true := by
  decide +kernel
theorem c800tlrr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tlrr.values = true := by
  decide +kernel
theorem c800tlr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265090) c800tlrl c800tlrr (by decide +kernel) c800tlrl_closed c800tlrr_closed
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18764241900) c800tll c800tlr (by decide +kernel) c800tll_closed c800tlr_closed
theorem c800trll_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trll.values = true := by
  decide +kernel
theorem c800trlr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trlr.values = true := by
  decide +kernel
theorem c800trl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3770418173662) c800trll c800trlr (by decide +kernel) c800trll_closed c800trlr_closed
theorem c800trrl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trrl.values = true := by
  decide +kernel
theorem c800trrr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trrr.values = true := by
  decide +kernel
theorem c800trr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3770310667447) c800trrl c800trrr (by decide +kernel) c800trrl_closed c800trrr_closed
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1904494214630) c800trl c800trr (by decide +kernel) c800trl_closed c800trr_closed
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 2) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1629537476054) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 21803433237
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3340cc13f30430cd3c03000c1000c3c0303c0c0f0c1
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f00cfbc33e00cfc003ecc0c830f2cc3cbc03e
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 21803433337
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcff200f833e30c8f320304ccd3f34cf2
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 21803433357
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc13037f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc03e0cf803f3cc8cf23334fcd30c8ff2
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 21803433477
noncomputable def c804tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc805d988072bb48de326caed1d98c9b2bb48de20001231d98800048c00000000602293800018022ce00006023788072bb4
noncomputable def c804tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b2d9365140ec8e4d945bc6ed93651731bb64d9450000d955ce6f1b8e4d945bc52000e477314800391d0116000e47731b8e4d945
noncomputable def c804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15030033) c804tll c804tlr
noncomputable def c804trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc6ed93632af1b8e4d8cacc6e39363280ec8e4d8cabc6e000e32b31b80038cacc520000e080458000382000800016380ec80038ca
noncomputable def c804trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x749b2ae7000801caabe378c9b26df766326c9b7e37880726a703b2d9363280070072cd6001d26cb359d9880726a7
noncomputable def c804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3512132229322) c804trl c804trr
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235318334338) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x24d900726c9a39340018000), (unpackWindows 11 3 5 0x76731bde3776631bc4007008bcc5378a40020000), c804t⟩
theorem c804tll_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tll.values = true := by
  decide +kernel
theorem c804tlr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tlr.values = true := by
  decide +kernel
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15030033) c804tll c804tlr (by decide +kernel) c804tll_closed c804tlr_closed
theorem c804trl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trl.values = true := by
  decide +kernel
theorem c804trr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trr.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3512132229322) c804trl c804trr (by decide +kernel) c804trl_closed c804trr_closed
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235318334338) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 21803433557
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3fc803e0cf8f323334fcd30c8cf2
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 21803433577
noncomputable def c806tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xed5a000e474045800391d6d5a000e4740000003201ab636cdb791dd8db36de400003965c46ad8cb36de4ab6201cb791dd88072de4ab620001230000000018022ce0000602ad3800018077620001231dd8cb36de4
noncomputable def c806tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xee8009ac66d5a0026b1bb568009ac6ab6a0001a9bb56800038200080001639dda80006a601160000e0bb56e6d9b5503bb9b66d540ee8e59b556d5a3966d57b568e59b556d5b9b66d55b568000382
noncomputable def c806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107845433) c806tll c806tlr
noncomputable def c806trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1d2cdbb980eee6d98da001c01cbb99b56e6d98daed5a39663680ee8e598daed5b9b663680ee80038ca6d5a000e32bb5680038caed5b9b6eb1bb568e5bac603ba396eb19b56e6dbac603bb9b6eb19b568e598da
noncomputable def c806trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x75b36cf7776b6cdb2dc0074b36cf7776b2cdb2dddda8072cb7ab6b2cdb2deadadb36cb7000801cb2beadadb366ee776b6cd9bbaadacb366eeab6a01c9bb9dda80726ee776b2cd9bbaada8072cb7
noncomputable def c806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974693606) c806trl c806trr
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878660594374) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19b6472cdb36966c01c80018000), (unpackWindows 9 3 5 0x1dd776b56d400776ad6d5a022c0020000), c806t⟩
theorem c806tll_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tll.values = true := by
  decide +kernel
theorem c806tlr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tlr.values = true := by
  decide +kernel
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107845433) c806tll c806tlr (by decide +kernel) c806tll_closed c806tlr_closed
theorem c806trl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trl.values = true := by
  decide +kernel
theorem c806trr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trr.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974693606) c806trl c806trr (by decide +kernel) c806trl_closed c806trr_closed
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878660594374) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 23083433237
noncomputable def c807tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f3003c033000c3030f0c3330
noncomputable def c807tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c0cf03000c0fc33f0ffc300c
noncomputable def c807tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15600) c807tlll c807tllr
noncomputable def c807tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff073c13f07cc1c304cc10f07fcc0f333ccc330f0cfc300ccf3300c1
noncomputable def c807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c807tll c807tlr
noncomputable def c807trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f803ec0f8ff233cbcf2ffc80f23ccbf3230cbccd3f37fcdf0cb0f2
noncomputable def c807trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffffecff8ffe0cffcfec3f8cfefcf833eccf8f3e03f83fe
noncomputable def c807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c807trl c807trr
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c807t⟩
theorem c807tlll_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tlll.values = true := by
  decide +kernel
theorem c807tllr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tllr.values = true := by
  decide +kernel
theorem c807tll_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15600) c807tlll c807tllr (by decide +kernel) c807tlll_closed c807tllr_closed
theorem c807tlr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tlr.values = true := by
  decide +kernel
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c807tll c807tlr (by decide +kernel) c807tll_closed c807tlr_closed
theorem c807trl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807trl.values = true := by
  decide +kernel
theorem c807trr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807trr.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c807trl c807trr (by decide +kernel) c807trl_closed c807trr_closed
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 23083433257
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cd0c0cbc0c1c0304c0c10c334f30cfcc30330c000c0f030ccc3000c1
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33ff0cfc033f000fb003ec0cff3cf23f3cbccf2c33c8ccf20f3cbfcf2
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 23083433337
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e0cfccf23fc803e30c8f320304ccd3f340f2
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 23083433377
noncomputable def c810tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c33cf000c3c30fcc3ff0
noncomputable def c810tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbfcd30cbccdff300c13334fcd
noncomputable def c810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c810tll c810tlr
noncomputable def c810trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3effc803e30fbcf2fcc80f233c8ff2
noncomputable def c810trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccfe3cfbf3e03fbcfe
noncomputable def c810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c810trl c810trr
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c810t⟩
theorem c810tll_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tll.values = true := by
  decide +kernel
theorem c810tlr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tlr.values = true := by
  decide +kernel
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c810tll c810tlr (by decide +kernel) c810tll_closed c810tlr_closed
theorem c810trl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810trl.values = true := by
  decide +kernel
theorem c810trr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810trr.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c810trl c810trr (by decide +kernel) c810trl_closed c810trr_closed
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 23083433397
noncomputable def c811tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c811tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3230cbc323cc8fcd0304ccdf337fcd
noncomputable def c811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c811tll c811tlr
noncomputable def c811trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cfbff233cbcf23fc803e
noncomputable def c811trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f03f8cfef3f8c3f
noncomputable def c811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c811trl c811trr
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tll_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tll.values = true := by
  decide +kernel
theorem c811tlr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tlr.values = true := by
  decide +kernel
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c811tll c811tlr (by decide +kernel) c811tll_closed c811tlr_closed
theorem c811trl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811trl.values = true := by
  decide +kernel
theorem c811trr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811trr.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c811trl c811trr (by decide +kernel) c811trl_closed c811trr_closed
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 23083433437
noncomputable def c812tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c812tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbfcd30cbccdfff00c13334fcd
noncomputable def c812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c812tll c812tlr
noncomputable def c812trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3effc803e30fbcf2fcc80f233c8ff2
noncomputable def c812trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccfe3cfbf3e03fbcfe
noncomputable def c812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c812trl c812trr
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812tll_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tll.values = true := by
  decide +kernel
theorem c812tlr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tlr.values = true := by
  decide +kernel
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c812tll c812tlr (by decide +kernel) c812tll_closed c812tlr_closed
theorem c812trl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812trl.values = true := by
  decide +kernel
theorem c812trr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812trr.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c812trl c812trr (by decide +kernel) c812trl_closed c812trr_closed
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 23083433457
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd3c307f0c10c337f33c000c0f0300ccf000c1
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cffc03e00cfffcf2cc0c80cf23f3c8003e
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 23083433477
noncomputable def c814tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c814tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32ff34c32f0cbccdfff00c13334fcd
noncomputable def c814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c814tll c814tlr
noncomputable def c814trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e00f8c3ef0f8ff203c8cf2f3cbff2
noncomputable def c814trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcfefcf80fe33fbffe
noncomputable def c814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c814trl c814trr
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c814t⟩
theorem c814tll_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tll.values = true := by
  decide +kernel
theorem c814tlr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tlr.values = true := by
  decide +kernel
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c814tll c814tlr (by decide +kernel) c814tll_closed c814tlr_closed
theorem c814trl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814trl.values = true := by
  decide +kernel
theorem c814trr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814trr.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c814trl c814trr (by decide +kernel) c814trl_closed c814trr_closed
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 23083433537
noncomputable def c815tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3cf3c03f000c3c30fcc3ff0
noncomputable def c815tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd30c8ccdf334fcdfff00c1f3f03fc3ff03c1
noncomputable def c815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c815tll c815tlr
noncomputable def c815trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cfbff200f8c3e33cbcf23ccbf3203c8ff2
noncomputable def c815trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3ff3f83fefcf80fe33f8ffe
noncomputable def c815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c815trl c815trr
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c815t⟩
theorem c815tll_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tll.values = true := by
  decide +kernel
theorem c815tlr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tlr.values = true := by
  decide +kernel
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c815tll c815tlr (by decide +kernel) c815tll_closed c815tlr_closed
theorem c815trl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815trl.values = true := by
  decide +kernel
theorem c815trr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815trr.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c815trl c815trr (by decide +kernel) c815trl_closed c815trr_closed
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 23083433577
noncomputable def c816tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c816tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32ff34c32f0cbccdfff00c13334fcd
noncomputable def c816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c816tll c816tlr
noncomputable def c816trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e00f8c3ef0f8ff203c8cf2f3cbff2
noncomputable def c816trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cffcfefcf80fe33f8ffe
noncomputable def c816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c816trl c816trr
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816tll_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tll.values = true := by
  decide +kernel
theorem c816tlr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tlr.values = true := by
  decide +kernel
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c816tll c816tlr (by decide +kernel) c816tll_closed c816tlr_closed
theorem c816trl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816trl.values = true := by
  decide +kernel
theorem c816trr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816trr.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c816trl c816trr (by decide +kernel) c816trl_closed c816trr_closed
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 23083433597
noncomputable def c817tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0ffc3cf3f3c33f3ff030f3f3000c3c30f3c3c3c
noncomputable def c817tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233cbc323ccbf323f37fcd0304ccdf334c32
noncomputable def c817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c817tll c817tlr
noncomputable def c817trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfe3cfbf3e03f8c3ef0fbff20fc8ff200f833e
noncomputable def c817trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f3ffbffe0cfc0ff
noncomputable def c817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c817trl c817trr
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c817t⟩
theorem c817tll_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tll.values = true := by
  decide +kernel
theorem c817tlr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tlr.values = true := by
  decide +kernel
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c817tll c817tlr (by decide +kernel) c817tll_closed c817tlr_closed
theorem c817trl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817trl.values = true := by
  decide +kernel
theorem c817trr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817trr.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c817trl c817trr (by decide +kernel) c817trl_closed c817trr_closed
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 24875433217
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd0f3c000c10c3343f30000c0f0300ccc030f0
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0f030330c003e0c0c80c3200cc80303
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 25131433217
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cd0cc343f0d0c034fff0003043c0d3f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f000fc00f3033cc0c3f000f833320fcc830320cf343fcd0f0c80c3e
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 6187473217
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfd3f043c1cf07fc10304cf0f3c00f000c3c30c3c30c1
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc03c033c0cfc0f03f803e30f8c323ff7ffdf0cb0fe
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 7723473397
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30c803e003c0c100c3c303030cfd
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 11947473217
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f33f4c3200c3c30030403e
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 12587473217
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c0fe00f8c3e00ccc3233f7cfd0304030f0c00f00f07c32
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 20523473297
noncomputable def c824tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff03333cccf3c03f000c3c3033c0ff0
noncomputable def c824tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320ff4ffdfff4cfdff300c10f07cfd
noncomputable def c824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c824tll c824tlr
noncomputable def c824trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffef3f83fe3ff80fe00f8c3ef0f8cfe
noncomputable def c824trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c824trl c824trr
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c824t⟩
theorem c824tll_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tll.values = true := by
  decide +kernel
theorem c824tlr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tlr.values = true := by
  decide +kernel
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c824tll c824tlr (by decide +kernel) c824tll_closed c824tlr_closed
theorem c824trl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trl.values = true := by
  decide +kernel
theorem c824trr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trr.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c824trl c824trr (by decide +kernel) c824trl_closed c824trr_closed
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 20523473397
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x44800399d00010cbc8040005b2f2010113ad56dd13d6eb5ad5401120d56dd000000032014f5a006b5513d68000d2c0112002e1300002e1979000000000600893800018000015b65e413d6835ad54
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x227a0d6aadc89eeb5aab70009aadb29c899800058f000805c329c89e801aab7011205c3b9889e83556da227bad55b6800256d94be000800012380022e194be227a002db08044eab6ee6
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829634) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ad681ad001aadb2b86755b6b5506aa05c00058000), (unpackWindows 4 3 5 0x227a02240020000), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829634) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 24491473217
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fff0fc3c330fc0ff30c8cfd0ff40c100c3c3003f403e
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 24555473217
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03fbc3200f8c3e33f7cfd00c3c300304c32
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffff83c3f3f83fe3ffbc3f
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 24875473217
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0f0c33200fbc3f0ff40c133f4cf000c3c303fc0c32
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 25131473217
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff00f8ffd30c80c100c3c3033f43f3
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
