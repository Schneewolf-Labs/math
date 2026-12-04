import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c1577M : Machine 4 := unpackMachine4 1128781217
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333f8ffef0c8ffdfff4c3ef3f7c3d33f40f100c3c310fc43fd
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 1128789217
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0ccc3e0ff8ffe33f7cfd00c3c3103c7c32
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 1192693337
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc33f0c8c3e33fbc3103c4c0c00c000cf033c0d
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 1192693357
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc32f034c3230f800df0c40f1f0300300030c0c00c4c0d
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 1192693437
noncomputable def c1581tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f3f0fcfc03ff03c3c3f0f0000c3f03003cc033f0
noncomputable def c1581tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c43f3c3fcf3ff3c3ccf3f33c3c0f3f03c0ccf00f3c
noncomputable def c1581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1581tll c1581tlr
noncomputable def c1581trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3433cd3cf37f3cdfc034f0cd033c4f3f13ffc7f0cd
noncomputable def c1581trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cff0fefcffbfffe0c0f83f3e3ff37ffcdfc0c8f0fe
noncomputable def c1581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1581trl c1581trr
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1581t⟩
theorem c1581tll_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tll.values = true := by
  decide +kernel
theorem c1581tlr_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tlr.values = true := by
  decide +kernel
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1581tll c1581tlr (by decide +kernel) c1581tll_closed c1581tlr_closed
theorem c1581trl_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581trl.values = true := by
  decide +kernel
theorem c1581trr_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581trr.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1581trl c1581trr (by decide +kernel) c1581trl_closed c1581trr_closed
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 1192693537
noncomputable def c1582tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f0333c0fcf0f03c000c003f003fc3f03c
noncomputable def c1582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3f3fc03ff033fcfc3f00cfc00ff0f3fc
noncomputable def c1582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c1582tll c1582tlr
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cc33fe0fff8f0fefc0c8303efc3f8f3cd3c334fccd03fc7fffc3c0c400f1fc034ffcd
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1582t⟩
theorem c1582tll_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tll.values = true := by
  decide +kernel
theorem c1582tlr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tlr.values = true := by
  decide +kernel
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c1582tll c1582tlr (by decide +kernel) c1582tll_closed c1582tlr_closed
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 1192693557
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c40cf13f3c4f0f1fc0c400f1fc3c7f33c0ccf0f33cfc0f0003000cc0f03c00cf0f031
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0333c3fbf0fe0ccf8303efc0fbf33eff3343ccd3f337f0cd0c334f0cd03337f032
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 15272717217
noncomputable def c1584tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc3f3f00ffc3f0f0000c3f0303c3c033f0
noncomputable def c1584tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd0cf34f3cdfcf34f0cd3c0c400f1fc037f0cd
noncomputable def c1584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1584tll c1584tlr
noncomputable def c1584trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf333c3fbf0fefc0cc0cf23ff37ffcdfc0c8303e
noncomputable def c1584trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33ffc0fc333f3ccfc0f3f
noncomputable def c1584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c1584trl c1584trr
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1584t⟩
theorem c1584tll_closed : every (GhostNGram.checkLocal c1584M c1584S 2) c1584tll.values = true := by
  decide +kernel
theorem c1584tlr_closed : every (GhostNGram.checkLocal c1584M c1584S 2) c1584tlr.values = true := by
  decide +kernel
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 2) c1584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1584tll c1584tlr (by decide +kernel) c1584tll_closed c1584tlr_closed
theorem c1584trl_closed : every (GhostNGram.checkLocal c1584M c1584S 2) c1584trl.values = true := by
  decide +kernel
theorem c1584trr_closed : every (GhostNGram.checkLocal c1584M c1584S 2) c1584trr.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 2) c1584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c1584trl c1584trr (by decide +kernel) c1584trl_closed c1584trr_closed
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 2) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 1192733537
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccfef3f8ffefff7c32f0f4cfdf3f4c3e
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 1192773257
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f1ff303cc3f33c313330ff0ffc3cf000c0cf00fc3ccc
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3333fbc3230fbcfe3ff43fdcff70fdf0f40fdf3f7ffd
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 1192773337
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x95a432812acb500000ca5000ab000002810156d066d9b540156db66d9b540000000003281000abcdb3693400005066d2b2c00005b66d2b2c00000cda56914000000000018000000b4ad2180000ab003369140156500019b54
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2adaf003368cb2adafcdb368cb0156db66d27da0156db66d1abe0156d066d27da2aca70000048300005b4ad258e0156500009a9e01565000003822adb5cdb36cc5000abcda566c9000050000058e0156d066d1abe
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 753942857477317) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0xb66d9066d900019cdb3600336cda56b66d2066d2b4ad200000), (unpackWindows 5 4 5 0x156d000ab015650000500000), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 3) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 3) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 3) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 753942857477317) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 1192773357
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1268ca0400049b26952aca005651005580002810000000ca04002b64f92c000af93e4b00003e4d18000000000600000364d180000b59364b0002d64f92c
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aca00262796538000483000ad935638002be4d58e000b593563805582b27b52aca0000e08055c9b27b501560ac9a556588000aa5015727c9ed4002800058e
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77538965) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x5415949f29365593df27b64fac9af935b268000), (unpackWindows 4 3 5 0x15655940028000), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77538965) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 1192773377
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf1f3c7c3100c0cccf3300f1
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8f3e30fbc3e0cfbf3e
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 1192773437
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc32f0f4cfdf3f4c3e
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 1192773537
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c03f033f03fc
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333fbcfe3ffbc32f0f7cfdfff4c3e
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 1192773557
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccfef3f8ffefff7c32f3f43fd3ff4c3e
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 1192781217
noncomputable def c1593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcfe3ff8c3efff7c3233f83fd33f7cfd0fc4030f0c40f1f0f4ffd
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1593t⟩
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  decide +kernel
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 2536645297
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc33f0c80f1c3c4c3ecf330cc0f3300c00c000c0333c31
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fff3003f3f3c3cc3f33fcc0cf
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 8936645257
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc3ec3c7c32f0cff0cf0c730c00c030c3c300f1
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 8936645277
noncomputable def c1596tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc33c00c0cc33330c30cc3c330000c00330c0cc0c00c
noncomputable def c1596tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c40cf1c33c4ccf1c03c4f0f13c0c7f031003c7f0f1
noncomputable def c1596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c1596tll c1596tlr
noncomputable def c1596trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfbc0f20c0fbf03ec00cbf032cf3c4fcf1ff3c4c0f2
noncomputable def c1596trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0033f00cf3c33ff0333ccfbf33e0c0cf300f
noncomputable def c1596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c1596trl c1596trr
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1596t⟩
theorem c1596tll_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tll.values = true := by
  decide +kernel
theorem c1596tlr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tlr.values = true := by
  decide +kernel
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c1596tll c1596tlr (by decide +kernel) c1596tll_closed c1596tlr_closed
theorem c1596trl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trl.values = true := by
  decide +kernel
theorem c1596trr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trr.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c1596trl c1596trr (by decide +kernel) c1596trl_closed c1596trr_closed
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 8936645297
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25294832aca0000e08002800058e594e000120c0558000281000000006000558130714000156c9c500000003281
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x736adacb000156d5aecab70009ac3001c9ab6b2c002a6ad92f000156a520c00036ad4832aca002607c05581356bb
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 55743619) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55b5026adab5356d5a96a5294a40048000), (unpackWindows 4 3 5 0x15655940028000), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 55743619) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 8936645337
noncomputable def c1598tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc33f30c3f033fc0c0cc33f00c03030300c000c0000c3c0303c0c
noncomputable def c1598tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffccbf0f2fc0cbfc32fccc8f3313fcc4f0313fc33ff0c3f0c400f1
noncomputable def c1598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c1598tll c1598tlr
noncomputable def c1598trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcffff3ffccff0f3ff3cff033ff0cc303efcfcbfff20f0fbf333
noncomputable def c1598trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ffccf3cf3ff3cf3c33ff0cfff03ff30fffc3cfccf
noncomputable def c1598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c1598trl c1598trr
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1598t⟩
theorem c1598tll_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tll.values = true := by
  decide +kernel
theorem c1598tlr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tlr.values = true := by
  decide +kernel
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c1598tll c1598tlr (by decide +kernel) c1598tll_closed c1598tlr_closed
theorem c1598trl_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598trl.values = true := by
  decide +kernel
theorem c1598trr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598trr.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c1598trl c1598trr (by decide +kernel) c1598trl_closed c1598trr_closed
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 8936645377
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1fc0c8f331fc0c43331fccc4f30cfcc33f00c000c0f00c0cc30f031
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cfff0fbf033fc03c0c3e0f0f8f03efc3c8303efc0f8fc3e
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 8936645397
noncomputable def c1600tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc30f0310fc30f30cfcc30ff0cff033f00c3f030300c000c0000c3c030330c
noncomputable def c1600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f80033fffcbfcf2fcfc8303effccbfc32fccc800f13ccc4ff31fc0cbf0f2
noncomputable def c1600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c1600tll c1600tlr
noncomputable def c1600trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03ff00f0003c0ff3fffcc300f00fcff0f3ff3cfff33ff0cff333003cff3f3
noncomputable def c1600trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3cf3cf3f33ffccffcf3fff0f3c33ffc0f0f03cfc0ffcc3ff0cf
noncomputable def c1600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3087) c1600trl c1600trr
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1600t⟩
theorem c1600tll_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tll.values = true := by
  decide +kernel
theorem c1600tlr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tlr.values = true := by
  decide +kernel
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c1600tll c1600tlr (by decide +kernel) c1600tll_closed c1600tlr_closed
theorem c1600trl_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600trl.values = true := by
  decide +kernel
theorem c1600trr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600trr.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3087) c1600trl c1600trr (by decide +kernel) c1600trl_closed c1600trr_closed
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 8936645457
noncomputable def c1601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0fbc3230fbc3333c7c3103c4f3c00c033cfcf3cf1
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1601t⟩
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  decide +kernel
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 8936645477
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333cc3e33cbcf2f0cc0f1fcf3c310cf003030f3c3c3cf3c32
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 8936645597
noncomputable def c1603tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3c7fcf1fc3c400f13c3c40cf13c0c4f33cfccf0033c000c003300ccf3f031
noncomputable def c1603tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33ffccf0333cf0cffc33c3ccf00fcff033033cc333e0c0fbf03efccf80ff3
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1603t⟩
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tl.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tr.values = true := by
  decide +kernel
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 10216653217
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f1c3c3c3100c303003c00f1
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccfef3fbc33f0c8c3e0c34f0dfc37c3e
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 11496645217
noncomputable def c1605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffcf833e3cfbc3330fbcf1f0c80f100c3c3133c7c3e
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1605t⟩
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  decide +kernel
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 15336645337
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3230fbc33f033c3100c000c30300f1
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 21736645237
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffc3203c70f130fbfcccf30fccc33003000300cc0f33c31
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 21736645337
noncomputable def c1608tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0300c0c0f030fc0c0c030f00c000c00c3000033f00c
noncomputable def c1608tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c43fcc3ff33ffcc0cf30f3cc0fc30ff0cffc33f3cc
noncomputable def c1608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3852) c1608tll c1608tlr
noncomputable def c1608trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cffff20c0f83c3eff0cbff323fcc400f1fc0cbf3f2
noncomputable def c1608trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffffcfffcffcffff3c3fff0ffffccff3f3fffccfcff
noncomputable def c1608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261171) c1608trl c1608trr
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0xfcf0c0), c1608t⟩
theorem c1608tll_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tll.values = true := by
  decide +kernel
theorem c1608tlr_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tlr.values = true := by
  decide +kernel
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3852) c1608tll c1608tlr (by decide +kernel) c1608tll_closed c1608tlr_closed
theorem c1608trl_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608trl.values = true := by
  decide +kernel
theorem c1608trr_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608trr.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261171) c1608trl c1608trr (by decide +kernel) c1608trl_closed c1608trr_closed
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 21736645397
noncomputable def c1609t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aca0025e7c002a5ec8af0001162520c00025294830000c4a520c000322c483000a000163800000032812aca0000e080003d9161400000000600055812f61401560000a056538000483
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3d91025ec8b12f64589625294a40048000), (unpackWindows 4 3 5 0x15655940028000), c1609t⟩
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609t.values = true := by
  decide +kernel
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 21736645497
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3230fbc33fff3c3100c03fc3ff00f1
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 21736645597
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aca0025e7c002a5ed8af000116a520c00025294830000d4a520c000362d483000a000163800000032812aca0000e080003db169400000000600055812f69401560000a056538000483
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3db1025ed8b52f6c5a96a5294a40048000), (unpackWindows 4 3 5 0x15655940028000), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 232997257
noncomputable def c1612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13333ccc00c00f0c3c3c31
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00ccfef3f800300cbc32ffc700df034c3e
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1612t⟩
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 424997257
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f8003f0cbcf1c034c3ec3c7c3103c4ccc00c3030f330cf1
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 425037257
noncomputable def c1614tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccc30f30c0cc3c330cccc0f0c0300c000c03030030c03c0c
noncomputable def c1614tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc303400f1c0037c00d3f0c4c331300c4f031330c4f331
noncomputable def c1614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1614tll c1614tlr
noncomputable def c1614trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33332fcccbf032cf0cbfc32c0337c0cdc0c37c30d003373032
noncomputable def c1614trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0cfc0300c0cc3033000cf003fc3c8303e0f0f8cc03
noncomputable def c1614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1614trl c1614trr
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248845) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c1614t⟩
theorem c1614tll_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tll.values = true := by
  decide +kernel
theorem c1614tlr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tlr.values = true := by
  decide +kernel
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1614tll c1614tlr (by decide +kernel) c1614tll_closed c1614tlr_closed
theorem c1614trl_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614trl.values = true := by
  decide +kernel
theorem c1614trr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614trr.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1614trl c1614trr (by decide +kernel) c1614trl_closed c1614trr_closed
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248845) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 553037257
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00cc3ef0c803ef0fbc3103c7ccc00c0ccc30c700d
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 425117257
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc330f8cc3c0f40f1c3c7c32f333f0c333330c00c030c3c33c31
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 553117257
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff3e330c33e30fbc3e3cfb03d33c7cf1f0c40303333ccc03c7c32
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 3880973297
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7c3103c70f1c3c0ccc00c303003c3ccc
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec03cc3ef0f8cfef034032cfc4ff1ffc7c32
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 3881117297
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7c3103c70f13333ccc00c00f0c3c0c31
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccfef3fb00ff0cb03effc7c3d00c8c3e
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 5544965297
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00f30fbcf1f0cbc3ec3c7c3103c4ccc00c3030f330cf1
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 7721037297
noncomputable def c1621tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c334fc313cf30f0313ccc4f3303c3300c30000c0f0303f0c0fccc
noncomputable def c1621tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cff333c030ff003fcc0ff0c3ffcf20c0fbf332fc0cbfc32fc3c83c3e
noncomputable def c1621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1621tl c1621tr
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1621t⟩
theorem c1621tl_closed : every (GhostNGram.checkLocal c1621M c1621S 2) c1621tl.values = true := by
  decide +kernel
theorem c1621tr_closed : every (GhostNGram.checkLocal c1621M c1621S 2) c1621tr.values = true := by
  decide +kernel
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 2) c1621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1621tl c1621tr (by decide +kernel) c1621tl_closed c1621tr_closed
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 10280973297
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf10330ccc00c303003c3ccc
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0f8cfe003fc32f03403230c8c3e
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 10281037297
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037c3103c43f13333ccc00c00f00330c31
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0f30fbc3e30cbc3200f8cfe
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 10281117297
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f403233c7cf10fc7cccf0c40cc00c00f033300f1
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccfe003f00f0cf8f3ef0c8c3ef0fbf3e
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 12072965297
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03c03fc3e00f8c3e300fc3103c7ccc00c0ccc30c7c32
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 14121101297
noncomputable def c1626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d03f4ff10fc73f1ffc7c3103c4ccc00c0c30f3330f1
noncomputable def c1626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec0ffcfe30f8cfe3ff8ffdfff43fd33f7cfdcff7c32
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1626t⟩
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tl.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tr.values = true := by
  decide +kernel
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 14121109297
noncomputable def c1627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf031003c43fcc33f33cfcccff30f0cc03f3030cc000c33030cc3330fcc
noncomputable def c1627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ffcc3ff300ffc03f00fff33f23cfcbf032303f7c0fd0cfc8303e
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1627t⟩
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627tl.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627tr.values = true := by
  decide +kernel
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 18344965297
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccf0c700c00c30300030ccc
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc003300cc3e33c7cf1f0cbc3e
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 20520973297
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1c3c4cf1f0c4cccf3300f10330cf0f3c00f000c3030c3c30cc
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3f803ff0fbc3230f8cfe3f343cdcf37ff1cfc4ff1f037fcd
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 20520997297
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0cf34f3cd03fc4f031003c4f0cd3ffc00ff00ffc033f0000c0f0f03cfc0f0cc
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcffff0ffc03ff30ffc0fff303fc3ffef00fc303e3ff37f0320cffbc0ff
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 20521037297
noncomputable def c1631tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccc3ffc000cc3c3300cf0000c000f03c3c0fcf0
noncomputable def c1631tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd3c034fc0d3fc3400f13c0c4fc313fcc403f1
noncomputable def c1631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c1631tll c1631tlr
noncomputable def c1631trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfe0c0f83c3e0c3fbf3f2fc0cbfc32ffccbfff2
noncomputable def c1631trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff03cffcf3ff0fffcc3ff00fc303f030fc3c3f
noncomputable def c1631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c1631trl c1631trr
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1631t⟩
theorem c1631tll_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tll.values = true := by
  decide +kernel
theorem c1631tlr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tlr.values = true := by
  decide +kernel
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c1631tll c1631tlr (by decide +kernel) c1631tll_closed c1631tlr_closed
theorem c1631trl_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631trl.values = true := by
  decide +kernel
theorem c1631trr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631trr.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c1631trl c1631trr (by decide +kernel) c1631trl_closed c1631trr_closed
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 20521053297
noncomputable def c1632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ec0ffffd0ff4ffdf0cbcccf0c7cf000c0cf033300f1
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1632t⟩
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  decide +kernel
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 20521077297
noncomputable def c1633tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cc03f30fff03c33033cc3cfc00ff0000c0f0f00cfc03ff0
noncomputable def c1633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff4f3fd03ff43ffd03fc4f0fd3ff30f031003c433fd
noncomputable def c1633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c1633tll c1633tlr
noncomputable def c1633trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc0ff3c3fff0fff00fff03f0c0f833fe0fff8c0ff
noncomputable def c1633trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffffcfff0fffcfffffcffc0ffff0ffc33ff3cffccfff
noncomputable def c1633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50175) c1633trl c1633trr
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1633t⟩
theorem c1633tll_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tll.values = true := by
  decide +kernel
theorem c1633tlr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tlr.values = true := by
  decide +kernel
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c1633tll c1633tlr (by decide +kernel) c1633tll_closed c1633tlr_closed
theorem c1633trl_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633trl.values = true := by
  decide +kernel
theorem c1633trr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633trr.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50175) c1633trl c1633trr (by decide +kernel) c1633trl_closed c1633trr_closed
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 20521117297
noncomputable def c1634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff400f103fc4f0fd3c3300fcc000c0f0f003fc0f031
noncomputable def c1634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03ff0cffc0fff0cff83ffe3fff7f0320c0fbc03f
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1634t⟩
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tl.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tr.values = true := by
  decide +kernel
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 23080973297
noncomputable def c1635tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5583ed9d001577fb674005d5fed44c0021fbb513005d03ed44c0175ffb513000282edc2c00017bb67000558007714000000006000005eed18000017bb5c500085eed44c
noncomputable def c1635tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaba03ffe5c2ae97fff970aba5effe5c2ae8007f970aba02ffe5c2ae9fbff970aba03f7e5c2ae97fdf970aba5ef7e5c2ae8005f970aba02f7e5c2ae9fbdf970aba7ff7e5c
noncomputable def c1635tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085373904) c1635tlll c1635tllr
noncomputable def c1635tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55dff7a350157ffde8d4055fef7a3501560bde8d4055def7a3501560fde8d40005db3281000176ce0540000003281000bfbb67a005580002810001768ca04002fdb3d2d
noncomputable def c1635tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2feed5ce000a0bddb880005ef76ba0175ffdda8805580176ba000b7bb57380087ef76a201740fdda88002feed58e000a0001638002deed58e00217bdda8805d5ff76a2
noncomputable def c1635tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110497154) c1635tlrl c1635tlrr
noncomputable def c1635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737257979484) c1635tll c1635tlr
noncomputable def c1635trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x75ef7bb70411fbdeedc00702f7bb70170005eedc10402f7bb704117bdeedcaba5fff6f22ae9fffdbc8aba7eff6f22ae80bfdbc8aba5eff6f22ae80ffdbc8ab70000b9f
noncomputable def c1635trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x174e0017fdf5d380bdff7cba47fffbb72e900ffeedcba45fffbb75d380003f7cba402ffbb72e917bfeedc1047ff7bb704100fdeedc1045ff7bb72e90007eedcba47effbb7
noncomputable def c1635trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2012183479) c1635trll c1635trlr
noncomputable def c1635trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x174e0000fff5d38005fffd74e5ffffdf5d39fbfff7d74e03fffdf5d39fffff7d74e001ffdf5d380bfff7d74e5ff7fdf5d39fbdff7d74e03f7fdf5d39ffdff7d74e5efffdf
noncomputable def c1635trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d397fffffd74e7ffffff5d397bffffd74e7efffff5d380fffffd74e7ff7fff5d38007fffd74e03f7fff5d397bdfffd74e7ef7fff5d397fdfffd74e02fffff
noncomputable def c1635trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1601489043455) c1635trrl c1635trrr
noncomputable def c1635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1601585512415) c1635trl c1635trr
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737123890930) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xffff7ffc1fffeffbdfe0bfc00ffff7bfee0fdff7bdef705ee005fff6dfed07dbfbb6f768000), (unpackWindows 6 3 5 0x5d1574002002ac0028000), c1635t⟩
theorem c1635tlll_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tlll.values = true := by
  decide +kernel
theorem c1635tllr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tllr.values = true := by
  decide +kernel
theorem c1635tll_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085373904) c1635tlll c1635tllr (by decide +kernel) c1635tlll_closed c1635tllr_closed
theorem c1635tlrl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tlrl.values = true := by
  decide +kernel
theorem c1635tlrr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tlrr.values = true := by
  decide +kernel
theorem c1635tlr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110497154) c1635tlrl c1635tlrr (by decide +kernel) c1635tlrl_closed c1635tlrr_closed
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737257979484) c1635tll c1635tlr (by decide +kernel) c1635tll_closed c1635tlr_closed
theorem c1635trll_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trll.values = true := by
  decide +kernel
theorem c1635trlr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trlr.values = true := by
  decide +kernel
theorem c1635trl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2012183479) c1635trll c1635trlr (by decide +kernel) c1635trll_closed c1635trlr_closed
theorem c1635trrl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trrl.values = true := by
  decide +kernel
theorem c1635trrr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trrr.values = true := by
  decide +kernel
theorem c1635trr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1601489043455) c1635trrl c1635trrr (by decide +kernel) c1635trrl_closed c1635trrr_closed
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1601585512415) c1635trl c1635trr (by decide +kernel) c1635trl_closed c1635trr_closed
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737123890930) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 23080997297
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f2fc0c8f0f23cf340ff13c334ffcd3c0c40fcc0ff30f0cc000c00ff00cf3000f1
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30fffc0ff00fffc3fff00fc33fe0fff8fff203fc83ff20c0f8c0ff
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 23081037297
noncomputable def c1637tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f3c7fccf0c7f31f3303cc00c03f03330fcc
noncomputable def c1637tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233cbfcdf0cbf323c37f0dffc4c0df037ccd
noncomputable def c1637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1637tll c1637tlr
noncomputable def c1637trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe3ffbf3e03f8cfe30fbc3e0fc8ff2ffc8f3e
noncomputable def c1637trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffff3f03ff0fff0ff33f00ff03f30fcf3f
noncomputable def c1637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1637trl c1637trr
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1637t⟩
theorem c1637tll_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tll.values = true := by
  decide +kernel
theorem c1637tlr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tlr.values = true := by
  decide +kernel
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1637tll c1637tlr (by decide +kernel) c1637tll_closed c1637tlr_closed
theorem c1637trl_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637trl.values = true := by
  decide +kernel
theorem c1637trr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637trr.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1637trl c1637trr (by decide +kernel) c1637trl_closed c1637trr_closed
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 23081053297
noncomputable def c1638tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1533cadd10002e66ba2401520cadd100004e6b614000000006000004e6b1800152001d850002826ba24
noncomputable def c1638tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1520000a04a98cf33b4c2a639cced30a98e673b4c2a62004ed30a988273b4c2a6339ced30a988333b4c
noncomputable def c1638tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22790977348) c1638tlll c1638tllr
noncomputable def c1638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a6209e5768002e6735d22a620065768054e7335ba01520ccd6e8054cf335ba000a09cd74805480135b2000a0001238002ce6b48e015399ce2b40004d63281015209ce2b4054ce738ad2a4a0000e080004e735b2
noncomputable def c1638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1638tll c1638tlr
noncomputable def c1638trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1939ce6bc05a00139af001809ce6bca98e7395da2a6399e5768a9883395da2a633ce5768a96000099f
noncomputable def c1638trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a5c0ce66bca974e799af2a5d99e66bca9700199af01680cce6bc05a4f339af01699cce6bca9702799af
noncomputable def c1638trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1718041007) c1638trll c1638trlr
noncomputable def c1638trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4c6d9ce733d31b0339ccf4c6d3ce733d31b4e79ccf4c6c006733d31b0279ccf4c6d99e733d31b4f33ccf4c6d99cf33d31b0333ccf4c6c09cf33ca9767399af4c6c000333d31b0013ccf4c6d39cf33d31b6733ccf
noncomputable def c1638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727811594671) c1638trl c1638trr
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728213460442) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xce733ce419ce6799cf209e400ce7339e660ccf339ce7304e6004e7358000), (unpackWindows 4 3 5 0x2a6202a40028000), c1638t⟩
theorem c1638tlll_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tlll.values = true := by
  decide +kernel
theorem c1638tllr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tllr.values = true := by
  decide +kernel
theorem c1638tll_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22790977348) c1638tlll c1638tllr (by decide +kernel) c1638tlll_closed c1638tllr_closed
theorem c1638tlr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tlr.values = true := by
  decide +kernel
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1638tll c1638tlr (by decide +kernel) c1638tll_closed c1638tlr_closed
theorem c1638trll_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trll.values = true := by
  decide +kernel
theorem c1638trlr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trlr.values = true := by
  decide +kernel
theorem c1638trl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1718041007) c1638trll c1638trlr (by decide +kernel) c1638trll_closed c1638trlr_closed
theorem c1638trr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trr.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727811594671) c1638trl c1638trr (by decide +kernel) c1638trl_closed c1638trr_closed
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728213460442) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 23081117297
noncomputable def c1639tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4fccff33ccc00c03f033303cc
noncomputable def c1639tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbffdf0cbcfd0fc7c3d33f4ffd
noncomputable def c1639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1639tll c1639tlr
noncomputable def c1639trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff83fe3ff8c3e0fc8ff2ffc8cfe
noncomputable def c1639trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c1639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1639trl c1639trr
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1639t⟩
theorem c1639tll_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tll.values = true := by
  decide +kernel
theorem c1639tlr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tlr.values = true := by
  decide +kernel
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1639tll c1639tlr (by decide +kernel) c1639tll_closed c1639tlr_closed
theorem c1639trl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639trl.values = true := by
  decide +kernel
theorem c1639trr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639trr.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1639trl c1639trr (by decide +kernel) c1639trl_closed c1639trr_closed
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 24872965297
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30cf3ef0f833efcfbc3233c7cf1f0c40303333ccc03c4c3e
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 40965337
noncomputable def c1641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc313ccc4f3cc3ff30f0310fc30f0cc000c00c0c0cc30fccc
noncomputable def c1641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0f0fbfcf2fcfcbfff2fcccbff32003c7f032ff0cbf0f2
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1641t⟩
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tl.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tr.values = true := by
  decide +kernel
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 104997357
noncomputable def c1642tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf33ccc0f330cc00c000c0330ccc
noncomputable def c1642tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc7c31ff30031c0c4331
noncomputable def c1642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1642tll c1642tlr
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0cc3e3fcbff2030ccf230cbc323c370f10c3730dfc37cf2
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1642t⟩
theorem c1642tll_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tll.values = true := by
  decide +kernel
theorem c1642tlr_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tlr.values = true := by
  decide +kernel
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1642tll c1642tlr (by decide +kernel) c1642tll_closed c1642tlr_closed
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 232997357
noncomputable def c1643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30cc3e030fc323c37f0d00f830d03c70f130c40303333cccf0c730d
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1643t⟩
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  decide +kernel
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 552997357
noncomputable def c1644tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c4033103cc403cc000c0f0cc033300fcc
noncomputable def c1644tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc30ffc8303e3030c3cf2fc0c833320c3c833f2
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1644t⟩
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tl.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tr.values = true := by
  decide +kernel
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 808997357
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f1c3c4c3100c0cccf333c31
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cfc32cc34f0dfc34c3e
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 872997357
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3f0c8f0dfc34c3e0c340f1c3c7ccc00c0cccf0c730d
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 1128997357
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f037cf10fc4ff1f0c40f100c0cccf330cf1
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfcfec0cc0f330fbc3e3c37f0df0c8cfe
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 1192997357
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f8c0f3fc0c833f20ffc80f31003c40fcc000c0f0cc3c0c4330d
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 1321037357
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c4fcf1fc3c400f13c3c40cf13c0c4f0ccfc330c330000c00330f0cc3f031
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0fff03c0c0f3ccfbf33e0f03c303efc0fbf30d0cc34f30dfc0c8333e
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 2601037357
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f0ffc8303e0c3c8330dfc0c833f203cc4f03100cc403cc000c0f0cc03f3000f1
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 7721037357
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10cc34fc313ccc4ff313cf30ffcc000c0f0cc3f330f031
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3e0303ff3f2fffc8303effccbf0f2fc0cbfc32fcccbfcf2
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 9001037357
noncomputable def c1652tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff30f3cc03f30fccc000c000cc3c33003cc
noncomputable def c1652tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc34ff31003c4f3313c0c4fc3100cc40f31
noncomputable def c1652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1652tll c1652tlr
noncomputable def c1652trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cbff320c3cbfc320c0cbf0320f0cbf332
noncomputable def c1652trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c303e0f0f83ff2ff3c833f2fcfcbfff2
noncomputable def c1652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1652trl c1652trr
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1652t⟩
theorem c1652tll_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tll.values = true := by
  decide +kernel
theorem c1652tlr_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tlr.values = true := by
  decide +kernel
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1652tll c1652tlr (by decide +kernel) c1652tll_closed c1652tlr_closed
theorem c1652trl_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652trl.values = true := by
  decide +kernel
theorem c1652trr_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652trr.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1652trl c1652trr (by decide +kernel) c1652trl_closed c1652trr_closed
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
