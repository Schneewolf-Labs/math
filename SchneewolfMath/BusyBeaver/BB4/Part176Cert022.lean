import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c1806M : Machine 4 := unpackMachine4 9001117457
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f43cfd003c7f03d0ccf4f03100cc403fc000c0f0fc03ff00f31
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf03f3c303e3c33c0ccf0f3c833f20fff7f0320c3c83ff2
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 10281117457
noncomputable def c1807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff3e333c33e30fbc3e3cfbc3d33c7cf1f0c403033f3cfc03c7c32
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1807t⟩
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  decide +kernel
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 20521117457
noncomputable def c1808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdf0c40f10fc43fc3ff0cfc00c03f0f3f3ffc
noncomputable def c1808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30f8cfe3ff7ffdf0c8ffe
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1808t⟩
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tl.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tr.values = true := by
  decide +kernel
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 23081117457
noncomputable def c1809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf0f4cfdf3f7c3103c4cfc00c03f0f3f03f1
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0ff8ffe0fc8c3e33fbffe
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1809t⟩
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 3880973497
noncomputable def c1810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c40fc00c0cf0f3c30fc
noncomputable def c1810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0c8c3e303ffcd0f373cd3f37032
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1810t⟩
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tl.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tr.values = true := by
  decide +kernel
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 3880997497
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37c3103c70f133f3cfc00c0cf0f3c0c31
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30fbc0f033fc323f37fcdc0c803e
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 3881053497
noncomputable def c1812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc0fc0c8ffdfff7c3203c7cfcf0c7cf000c0cf033f03fd
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1812t⟩
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  decide +kernel
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 3881077497
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3103c70f133f3cfc00c0cf0f3c0c31
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30fbc0f333fc323ff7ffdc0cb03e
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 3881117497
noncomputable def c1814tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1fc3f030313c0c430fc000c0f0f0fc3c0f0fc
noncomputable def c1814tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032fcff7c0323c0c833fd0c0f430fdcc3f4f3fd
noncomputable def c1814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1814tll c1814tlr
noncomputable def c1814trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0ff8f00ffc03c03fe0c0f800fec03f8c3fe
noncomputable def c1814trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcfc3f3c3fcf3ff3fc3cf00f3f03cf30f3c0fcf
noncomputable def c1814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196815) c1814trl c1814trr
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3c3f0cc00), c1814t⟩
theorem c1814tll_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tll.values = true := by
  decide +kernel
theorem c1814tlr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlr.values = true := by
  decide +kernel
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1814tll c1814tlr (by decide +kernel) c1814tll_closed c1814tlr_closed
theorem c1814trl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trl.values = true := by
  decide +kernel
theorem c1814trr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trr.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196815) c1814trl c1814trr (by decide +kernel) c1814trl_closed c1814trr_closed
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 5672965497
noncomputable def c1815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0c8c3ec00fc3103c4cfc00c00fcf3f0c32
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1815t⟩
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  decide +kernel
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 8296965497
noncomputable def c1816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300fc3230fbc03f0c4cfcf3f0c3c00c003cf0f00f1
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1816t⟩
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  decide +kernel
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 11944965497
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e000c00ff0c40f100c0cfcf3f3c32
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 12008965497
noncomputable def c1818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000fc3230f800f03c4031f0c4cfc00c00fcf3f0c32
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1818t⟩
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  decide +kernel
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 12648965497
noncomputable def c1819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e00cc00ff0c40f100c0cfcf3f3c32
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1819t⟩
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  decide +kernel
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 14121021497
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28f0ab250000ab38a0400061567150000000ca040dac6318e001520000a04000470a281036b85463800004713694036a3c2a3600548007694000000006012da80001800000ab4da500daaa318e0
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6c638acf001b855ab3c006aa38acf000b855a6e8002aa389aa000b18e26a8a968000a9f2a4a0000e08006aa31c55001b18c7154a968003c550000a8e14d40004638535001b8547154002800048e
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683288885) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x231c2a3800f1855a318aa31c2a23c280018000), (unpackWindows 5 3 5 0x152d001a02a40028000), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683288885) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 14121029497
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7cfc00c3c3033f3c31
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcf3efcfbc3ef337c3230f833e
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 14121101497
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c43f1f0f7cfc00c3c3033f3c31
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfe3ffbc320ff4ffdfff4c3e
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 14121109497
noncomputable def c1823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbc3230f8ffe33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1823t⟩
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  decide +kernel
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 14121117497
noncomputable def c1824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffc3230f83ff33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1824t⟩
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  decide +kernel
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 23081037497
noncomputable def c1825tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff3c31fcc7cfc00c03f033f0ffc
noncomputable def c1825tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fc37ccdff37c0d0fc7ff13034f0d
noncomputable def c1825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1825tll c1825tlr
noncomputable def c1825trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3cfbf3e03f8c3e03cbcf2ffcbc3e
noncomputable def c1825trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f3ffbffe00ffc3f
noncomputable def c1825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1825trl c1825trr
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1825t⟩
theorem c1825tll_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tll.values = true := by
  decide +kernel
theorem c1825tlr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tlr.values = true := by
  decide +kernel
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1825tll c1825tlr (by decide +kernel) c1825tll_closed c1825tlr_closed
theorem c1825trl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825trl.values = true := by
  decide +kernel
theorem c1825trr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825trr.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1825trl c1825trr (by decide +kernel) c1825trl_closed c1825trr_closed
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 23081117497
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffdf0cbcfdf0f4cfd3ff7c3103c4cfc00c03f0f3f03f1
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcffefffbcfe30f8cfe0ffbc3f
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 24424965497
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef0c40f1f0cbcfc00c00fc33f03fc
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 24808965497
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cc40f1f0c83fc00c0cfcf3f3c31
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30f83c3f0ffcff
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 25064965497
noncomputable def c1829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcfff0cbc3103c7cfc00c0cfc3ff0c3e
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1829t⟩
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  decide +kernel
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 1320997537
noncomputable def c1830tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x24e8401d36c9000001d36d3140001401d36c9001490001d3140000000000c009398000003000000136d30c00e8490001d314
noncomputable def c1830tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1493801cd7d0095c94db4d5385d72536d354e001494db4d5381577136cd7ca095dc4db35f285d77136cd7ca055c94db4d538
noncomputable def c1830tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1495952219944) c1830tlll c1830tllr
noncomputable def c1830tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x5d75db4d5709455d76d355c252575db4d5709452576d355c2500015b4d5709401576d355c255c95db4d5709400000000c5010052400001404e849000005011493874db4e1093900001cd4c15c2874db3531770a1d36cd4c5c93874db4e1000006d30c501
noncomputable def c1830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 407154317287232) c1830tll c1830tlr
noncomputable def c1830trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x149380003858575c91cd7d7390052474db393455c91cd7d7391572474db38d575c91d36ce3500524735f5ce495c91cd7d739
noncomputable def c1830trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1491400001c0895d76cd7d7715d75db35f5dc572576cd7d77100015b35f5dc401576cd7d7711495db35f5dc455d76cd7d771
noncomputable def c1830trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 407154309783905) c1830trll c1830trlr
noncomputable def c1830trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x5c93801d341bd75dc4db4ca571493801d341bc55dc4db4ca575c9380000607c015c4db4ca572577136d3295c95d74db3497e0055d36cd25f855d74db3497e1495c01cd25f800050000090e24e840000243800054db4c90e5c95c01cd25f975d74db3497e
noncomputable def c1830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 583037515466498) c1830trl c1830trr
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164690521083445) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x74db4db4c01d34db3401cd0001c0000), (unpackWindows 20 3 6 0x24e8575dc2577055dc0057175d72575c55d75c95c52570055d724e14938e8495d72495c9157240149000140000), c1830t⟩
theorem c1830tlll_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tlll.values = true := by
  decide +kernel
theorem c1830tllr_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tllr.values = true := by
  decide +kernel
theorem c1830tll_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1495952219944) c1830tlll c1830tllr (by decide +kernel) c1830tlll_closed c1830tllr_closed
theorem c1830tlr_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tlr.values = true := by
  decide +kernel
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 407154317287232) c1830tll c1830tlr (by decide +kernel) c1830tll_closed c1830tlr_closed
theorem c1830trll_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830trll.values = true := by
  decide +kernel
theorem c1830trlr_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830trlr.values = true := by
  decide +kernel
theorem c1830trl_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 407154309783905) c1830trll c1830trlr (by decide +kernel) c1830trll_closed c1830trlr_closed
theorem c1830trr_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830trr.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 583037515466498) c1830trl c1830trr (by decide +kernel) c1830trl_closed c1830trr_closed
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164690521083445) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 2600997537
noncomputable def c1831tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15277de2a400000032810001578ca052a90000281531403bef20054800028162a40000a04a9500efbc8000077d5e5000280efaa44aa4001de5000000001800000fabc600054800779462a4001de5229500efbc8
noncomputable def c1831tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a5403bd95e295000091f5314000247e29880ef4de000afabd238a9880ef4de532203bd3795228000382015277d54f4a9280003826452001d4f59149df78a94a9877de2a5314800753d4a98001d4f4002800048e
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311204407465) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1df57d5e03bc0038000), (unpackWindows 14 3 5 0x18a92552532314c4a98a54c531514a8a9532294c5202a40028000), c1831t⟩
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831tl.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831tr.values = true := by
  decide +kernel
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311204407465) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 7720997537
noncomputable def c1832tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fc03ff0fcfc03fc0f0fc0cff0fc303ccc0f030000c030300f0c0ff30
noncomputable def c1832tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccd3cf34f0cd0033430cd0f334ff31003c4fc313fff0f0313ccc40ff1
noncomputable def c1832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1832tll c1832tlr
noncomputable def c1832trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffe0003c3c3efffc8303e0cffbf0f2ff3cbf332fc0cbfc32ffccbf3f2
noncomputable def c1832trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f3fcfcff3c3fc0cff333cc30ff0c3ccc0ff003c0c0ff303ccf0f
noncomputable def c1832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c1832trl c1832trr
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1832t⟩
theorem c1832tll_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832tll.values = true := by
  decide +kernel
theorem c1832tlr_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832tlr.values = true := by
  decide +kernel
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1832tll c1832tlr (by decide +kernel) c1832tll_closed c1832tlr_closed
theorem c1832trl_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832trl.values = true := by
  decide +kernel
theorem c1832trr_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832trr.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c1832trl c1832trr (by decide +kernel) c1832trl_closed c1832trr_closed
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 9000997537
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf103fc4f3313fff0f0313fcc4f3fc03ff0f0fc000c00ff00cff03ffc
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cff3f3fc00f0cff83ffef033ff3f2fffcbf0323cf34ffcdfc3c8303e
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 10280997537
noncomputable def c1834tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc0fff003fc0cff0f3fc3c3f03cfc000c00ff00c3f0fcfc
noncomputable def c1834tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcd3c0c8f0cd3f334f3cd3fcc400f13c0c4fc313ccc40ff1
noncomputable def c1834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c1834tll c1834tlr
noncomputable def c1834trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff20c0fbf0f2ff3cbf3f2fccc8ff323f0cbfc323cccbff32
noncomputable def c1834trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f3fc0cff333fc3cff303fc30f0cff83ffef003fcf0f
noncomputable def c1834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c1834trl c1834trr
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1834t⟩
theorem c1834tll_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tll.values = true := by
  decide +kernel
theorem c1834tlr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tlr.values = true := by
  decide +kernel
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c1834tll c1834tlr (by decide +kernel) c1834tll_closed c1834tlr_closed
theorem c1834trl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834trl.values = true := by
  decide +kernel
theorem c1834trr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834trr.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c1834trl c1834trr (by decide +kernel) c1834trl_closed c1834trr_closed
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 14120997537
noncomputable def c1835tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc3f3f003fc30ff00cfc333f0000c03030cc0c0f3f0
noncomputable def c1835tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f3c0fc0c3f330fcfffc3303c0ffc33ff03ffc0c0fc
noncomputable def c1835tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c1835tlll c1835tllr
noncomputable def c1835tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff0f3fcfcff00ffcf0ff033fc00ff303fc30ff333fc
noncomputable def c1835tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc400f1c03c40ff13fff3fffcf3ff03ffccfff0f031
noncomputable def c1835tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c1835tlrl c1835tlrr
noncomputable def c1835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c1835tll c1835tlr
noncomputable def c1835trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33700cd30337c0cd3ffc7fff1f3fc43ff1cffc400cd
noncomputable def c1835trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff343fcdcff34ffcdc3f34cfcd3cf37f3cd03f37cfcd
noncomputable def c1835trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1835trll c1835trlr
noncomputable def c1835trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3ffe3fffbfffe3cffbf3fe0c0f833feccff83ffe
noncomputable def c1835trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffc0fffc3ffccfffc0ffcc3fff00ffc0ff00fffc3ff
noncomputable def c1835trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c1835trrl c1835trrr
noncomputable def c1835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1835trl c1835trr
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1835t⟩
theorem c1835tlll_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tlll.values = true := by
  decide +kernel
theorem c1835tllr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tllr.values = true := by
  decide +kernel
theorem c1835tll_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c1835tlll c1835tllr (by decide +kernel) c1835tlll_closed c1835tllr_closed
theorem c1835tlrl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tlrl.values = true := by
  decide +kernel
theorem c1835tlrr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tlrr.values = true := by
  decide +kernel
theorem c1835tlr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c1835tlrl c1835tlrr (by decide +kernel) c1835tlrl_closed c1835tlrr_closed
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c1835tll c1835tlr (by decide +kernel) c1835tll_closed c1835tlr_closed
theorem c1835trll_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trll.values = true := by
  decide +kernel
theorem c1835trlr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trlr.values = true := by
  decide +kernel
theorem c1835trl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1835trll c1835trlr (by decide +kernel) c1835trll_closed c1835trlr_closed
theorem c1835trrl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trrl.values = true := by
  decide +kernel
theorem c1835trrr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trrr.values = true := by
  decide +kernel
theorem c1835trr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c1835trrl c1835trrr (by decide +kernel) c1835trrl_closed c1835trrr_closed
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1835trl c1835trr (by decide +kernel) c1835trl_closed c1835trr_closed
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 20520997537
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf34f0cd0cf3400f103ff0f03103fc4f0fc0ffc0fff03cfc000303c3c033f003fc033fc
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30fffc0ff00fffc3fff00fc33fe0fffbf0320ff34ffcd0c0f8c0ff
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 21800997537
noncomputable def c1837tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f1b9df57c4015357d5f100549df57c4000a03bea90002beafaa44c6e77d5f12f1b8007794000077d5e500548007794000000006000003eaf1804c6e001de5000055f5794
noncomputable def c1837tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c6e77b62a6f1b9ded8a90000000ca0400055e3281015277b62a6378beafadc01520000a0637880efadcbc6f57d5f10a9880efadc2a62fabeb72f1b8000281
noncomputable def c1837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313142167492) c1837tll c1837tlr
noncomputable def c1837trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f1bd5f553d2a4a0000e08054d5f553d4c6e77d54f6f1b9df553d4c6f57d54f531b800753dbc6e001d4f531b80138a94c6f57b62a6f1bd5ed8a9bc6e004e2a40549df553d
noncomputable def c1837trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a54fabdb5e3753eaf6d78dd4000267ca9500ef6d78dd403bdb5ca98beafbb68de2fabeed8a9880efbb6000a0001238002beaf48e8de203beeda3788000bce
noncomputable def c1837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2435917546370) c1837trl c1837trr
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22772897961) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2afa9df57d5e03bc0038000), (unpackWindows 7 3 5 0x178dd31bc6f12a6202a40028000), c1837t⟩
theorem c1837tll_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tll.values = true := by
  decide +kernel
theorem c1837tlr_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tlr.values = true := by
  decide +kernel
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313142167492) c1837tll c1837tlr (by decide +kernel) c1837tll_closed c1837tlr_closed
theorem c1837trl_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837trl.values = true := by
  decide +kernel
theorem c1837trr_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837trr.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2435917546370) c1837trl c1837trr (by decide +kernel) c1837trl_closed c1837trr_closed
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22772897961) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 23080997537
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd3cf34f031003c40ff10cff00ffc000c00ff03c3f03ffc
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fff3ffc3ffef00ffc0ff3ffc8303efc0c8f0f23cfc833fe
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 1321037537
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f133c7cf1f0c4ffcfff00f1f3f33f033f30f000c30300fc03fc
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ff03cf0ffffbcfe3ff8c0ff0fbc3230fbccdffc7c0dff34cfe
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 7721037537
noncomputable def c1840tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f00fc33f003c00c00f00fc0c3c
noncomputable def c1840tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c43f1ffc7f313ff3ffcf0c40f1
noncomputable def c1840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1840tll c1840tlr
noncomputable def c1840trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbf32f337fcdf0cbcf2
noncomputable def c1840trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fc0f3c3fffe33fbcfe3ff8c0f
noncomputable def c1840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1840trl c1840trr
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1840t⟩
theorem c1840tll_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tll.values = true := by
  decide +kernel
theorem c1840tlr_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tlr.values = true := by
  decide +kernel
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1840tll c1840tlr (by decide +kernel) c1840tll_closed c1840tlr_closed
theorem c1840trl_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840trl.values = true := by
  decide +kernel
theorem c1840trr_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840trr.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1840trl c1840trr (by decide +kernel) c1840trl_closed c1840trr_closed
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 10281037537
noncomputable def c1841tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313ff3ffc30c7cfc00c03f033f03fc
noncomputable def c1841tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0dfc343f1fcc40f1f3c7ff1
noncomputable def c1841tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1841tll c1841tlr
noncomputable def c1841trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbff2f0cbf32f3c803e
noncomputable def c1841trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fc0f3c3fffe33fbcfe3ff8c0f
noncomputable def c1841tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1841trl c1841trr
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1841t⟩
theorem c1841tll_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tll.values = true := by
  decide +kernel
theorem c1841tlr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tlr.values = true := by
  decide +kernel
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1841tll c1841tlr (by decide +kernel) c1841tll_closed c1841tlr_closed
theorem c1841trl_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841trl.values = true := by
  decide +kernel
theorem c1841trr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841trr.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1841trl c1841trr (by decide +kernel) c1841trl_closed c1841trr_closed
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 15401037537
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1f037cf1f0c40f10fc43fc3ff0cfc00c03f0f3f3ffc
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffff8c3ff0fccfef3f8c3eff37c32f0f8ffe
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 16681037537
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f037ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcffe30ffc3fffc8c3eff37c32f3c8cfe
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 20521037537
noncomputable def c1844tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f003f3cfc
noncomputable def c1844tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0dfc343f1fcc40f1f3c7ff1
noncomputable def c1844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1844tll c1844tlr
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffffef3f8ffe30fff3ef0f8f3effcbc32fccbcf230f8cfe
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1844t⟩
theorem c1844tll_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tll.values = true := by
  decide +kernel
theorem c1844tlr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tlr.values = true := by
  decide +kernel
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1844tll c1844tlr (by decide +kernel) c1844tll_closed c1844tlr_closed
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 23081037537
noncomputable def c1845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f313ff3ffcf0c7cfc00c03f033f03fc
noncomputable def c1845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3c37f0df334c0df3c43f1ffc7c0d
noncomputable def c1845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1845tll c1845tlr
noncomputable def c1845trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfef0f8f3efcfbff2fcc80f2f3c8c3e
noncomputable def c1845trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfc03ff3f8ffefff8c3f
noncomputable def c1845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1845trl c1845trr
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1845t⟩
theorem c1845tll_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tll.values = true := by
  decide +kernel
theorem c1845tlr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tlr.values = true := by
  decide +kernel
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1845tll c1845tlr (by decide +kernel) c1845tll_closed c1845tlr_closed
theorem c1845trl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845trl.values = true := by
  decide +kernel
theorem c1845trr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845trr.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1845trl c1845trr (by decide +kernel) c1845trl_closed c1845trr_closed
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 1321077537
noncomputable def c1846tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03cf03f00ff03ffc3fff0fc3c0f3f0000c3c0303c3c3f3f0
noncomputable def c1846tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffc3c0c7cffc0fff0fffc3cff3f3fcfc3f3c3fc0cff00ffc
noncomputable def c1846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c1846tll c1846tlr
noncomputable def c1846trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffdffff4f3fdfcff43ffd03fc4f0fd003c4f0f1fc3c433fd
noncomputable def c1846trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff0cf3cf3ff3cf0fffbf00f0c0fbf03e0cff8f0cf
noncomputable def c1846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1846trl c1846trr
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1846t⟩
theorem c1846tll_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tll.values = true := by
  decide +kernel
theorem c1846tlr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tlr.values = true := by
  decide +kernel
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c1846tll c1846tlr (by decide +kernel) c1846tll_closed c1846tlr_closed
theorem c1846trl_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846trl.values = true := by
  decide +kernel
theorem c1846trr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846trr.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1846trl c1846trr (by decide +kernel) c1846trl_closed c1846trr_closed
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 2601077537
noncomputable def c1847tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15351e399b50000000ca040005e2328153680000a05ae680f1cd001520000a05cda0000281000a03c6e91cda0007894000078de25005480078940000000060000046f11805368001e2526a680f1cd0
noncomputable def c1847tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9aa603c559dae980f15676b9a000287c002c6f148e9a9a000287ca9680f175f6d0a0000e080549e376c52a4a0000e09d3500076c54b5c78e66d553500076c54b5c001db14002800048e
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007123597749) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1e378de203c40038000), (unpackWindows 13 3 5 0x39b45368d74e6a9a5ae6b9b3534a96ba6a54d402a40028000), c1847t⟩
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tl.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tr.values = true := by
  decide +kernel
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007123597749) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 7721077537
noncomputable def c1848tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcfc00ff030fc3c3f03cfc3f0f0f33c000c00ff03c0f0ff3c
noncomputable def c1848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff13c3f4f3313fcc400f13fff0f0313cff00ffc0fff0fc31
noncomputable def c1848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c1848tll c1848tlr
noncomputable def c1848trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff20c0fbf0f2ff3cbf3f2ff0cbf3323cff4fffdfc0cbff32
noncomputable def c1848trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3ff0cfff33ff3cfff03ff30f0cff83ffefc03fff0f
noncomputable def c1848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c1848trl c1848trr
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1848t⟩
theorem c1848tll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tll.values = true := by
  decide +kernel
theorem c1848tlr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlr.values = true := by
  decide +kernel
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c1848tll c1848tlr (by decide +kernel) c1848tll_closed c1848tlr_closed
theorem c1848trl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trl.values = true := by
  decide +kernel
theorem c1848trr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trr.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c1848trl c1848trr (by decide +kernel) c1848trl_closed c1848trr_closed
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 14121077537
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff0f0310fff3f3fc03ff0fffc0cff0f0fcfc3f00ff0000c3f030fc0f0f3fc
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3ffffffff03f0cff83ffefc3fcfffdfc0cbf0fd03fc4f0fd3cff4303e
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 15401077537
noncomputable def c1850tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ada77de2b00005e35794000a03bea90002c6f1aa40152001de51ab98007794000000006000003eaf18000011abc6000001df5794
noncomputable def c1850tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ae60000a056d5c6f1bb45b5603bef3005480002812a56fbc6ed16d5bef1bb4015378de2b12b6de378ac6adb78de2b0a95c6f1bb4
noncomputable def c1850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1835727288492) c1850tll c1850tlr
noncomputable def c1850trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a4a0000e09ab69df75c54adb78dd715ab6de375c5015277d56f4054de355bd0001578ca052b680075bd6ada001d6f52b69df75c5
noncomputable def c1850trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b571bc5b7ca95c6f16d75b5603bdb7d6d5bef16df5b56000267ca9580ef6d7000a0001238002beaf48e000b1abd238a95bef16d7
noncomputable def c1850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594103956354) c1850trl c1850trr
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x178dcefbde353beb1bc5f78c6af7d5e03bc0038000), (unpackWindows 8 3 5 0x6ae6d5b52b6adab2a5602a40028000), c1850t⟩
theorem c1850tll_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tll.values = true := by
  decide +kernel
theorem c1850tlr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tlr.values = true := by
  decide +kernel
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1835727288492) c1850tll c1850tlr (by decide +kernel) c1850tll_closed c1850tlr_closed
theorem c1850trl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850trl.values = true := by
  decide +kernel
theorem c1850trr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850trr.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594103956354) c1850trl c1850trr (by decide +kernel) c1850trl_closed c1850trr_closed
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 20521077537
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc43ffc3fff0f0310cff0f3fc000c00ff03c3f00ffc
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffff03ffc3fff3ff0c0f833fe3cff4fffdfc0c83ffe
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 21801077537
noncomputable def c1852tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd3c0c400f103fc433fc000c00ff03c3f00ffc
noncomputable def c1852tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffffc0fff0fffcffc33fe3fff7f0320c0f83ffe
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1852t⟩
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tl.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tr.values = true := by
  decide +kernel
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 3881117537
noncomputable def c1853tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16876cef40b4a00ed9bca52803b66f334a00ed9bca51e001da500001db369400000000600000366d1800152001da5000280ed9a4
noncomputable def c1853tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4da328101520000a0694780002810000000ca0699a1db3bd0a52876cef4334a1db3bd02e6876cef4339a1db3bd0
noncomputable def c1853tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775809612752) c1853tlll c1853tllr
noncomputable def c1853tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a3677cd1ce5203b5734b4780ed5cd000ad9df344b9480ed5cda51e001d6d734780075b5015276cd6d699480ed5cd
noncomputable def c1853tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x334cb677cd10172d9df344b4cb677cd1a532d9df34699a3677cd1a528d9df34734a3677cd12e68d9df34739a3677cd1
noncomputable def c1853tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775835581649) c1853tlrl c1853tlrr
noncomputable def c1853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2836691683485) c1853tll c1853tlr
noncomputable def c1853trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb4a00ed7ae000ad9b523a94a00077aecd28001deba8f28000382a672d9df34739cb677cd12a4a0000e08002800048e
noncomputable def c1853trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb9c9db34de2d3276cd37a94c9db34decd3276cd37a94a00007c6a66803b5ebb39a00ed7ae016876cdeb805c9db34de
noncomputable def c1853trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797254277038) c1853trll c1853trlr
noncomputable def c1853trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b66ba272e7276ae89e99c9daba27ce7276ae89e94c9daba27ce7276cd37805c9daba272d3276ae89f34c9daba27
noncomputable def c1853trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x334a0011a3f016876ae8fcb4a0011a3fa52800468fe99a00eba3fa52803ae8ff34a00eba3f2e6803ae8ff39a00eba3f
noncomputable def c1853trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775779433023) c1853trrl c1853trrr
noncomputable def c1853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2859539838174) c1853trl c1853trr
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797981506769) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db36cda03b40038000), (unpackWindows 18 3 5 0x339cd3392e739a6694c969901739cd299a1734cd294a50b4a00b4a51e02a40028000), c1853t⟩
theorem c1853tlll_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tlll.values = true := by
  decide +kernel
theorem c1853tllr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tllr.values = true := by
  decide +kernel
theorem c1853tll_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775809612752) c1853tlll c1853tllr (by decide +kernel) c1853tlll_closed c1853tllr_closed
theorem c1853tlrl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tlrl.values = true := by
  decide +kernel
theorem c1853tlrr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tlrr.values = true := by
  decide +kernel
theorem c1853tlr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775835581649) c1853tlrl c1853tlrr (by decide +kernel) c1853tlrl_closed c1853tlrr_closed
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2836691683485) c1853tll c1853tlr (by decide +kernel) c1853tll_closed c1853tlr_closed
theorem c1853trll_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trll.values = true := by
  decide +kernel
theorem c1853trlr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trlr.values = true := by
  decide +kernel
theorem c1853trl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797254277038) c1853trll c1853trlr (by decide +kernel) c1853trll_closed c1853trlr_closed
theorem c1853trrl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trrl.values = true := by
  decide +kernel
theorem c1853trrr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trrr.values = true := by
  decide +kernel
theorem c1853trr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775779433023) c1853trrl c1853trrr (by decide +kernel) c1853trrl_closed c1853trrr_closed
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2859539838174) c1853trl c1853trr (by decide +kernel) c1853trl_closed c1853trr_closed
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797981506769) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 7721117537
noncomputable def c1854tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00c00f00fc0f3c
noncomputable def c1854tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c43f1ffc7f313ff3ffcf0c40f1
noncomputable def c1854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1854tll c1854tlr
noncomputable def c1854trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbf32f3f7ffdf0cbcf2
noncomputable def c1854trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe33fbcfe3ff8ccf
noncomputable def c1854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1854trl c1854trr
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1854t⟩
theorem c1854tll_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tll.values = true := by
  decide +kernel
theorem c1854tlr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tlr.values = true := by
  decide +kernel
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1854tll c1854tlr (by decide +kernel) c1854tll_closed c1854tlr_closed
theorem c1854trl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854trl.values = true := by
  decide +kernel
theorem c1854trr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854trr.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1854trl c1854trr (by decide +kernel) c1854trl_closed c1854trr_closed
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 10281117537
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d3fc7ff1f3c40f133c43f1fff03fc3ff0cfc00c03f0f3f3c31
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffffbcfe3ff8ccffcf833e3cf8c3efff7c32f0f8cfe
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 14121117537
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c3133f3cfc00c03f0f0f03fc
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff30f8cfef3f7ffdf0c8ffe
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 15401117537
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff30f8cfef3f7ffdf0c8ffe
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 16681117537
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f7cfdf0c40f10fc43fc3ff0cfc00c03f0f3f3ffc
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe33ffcff33fbcfef0c8c3ef0f8ffe
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 20521117537
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff30f8cfef3f7ffdf0c8ffe
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 23081117537
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f43f1f0c40f1f0f43fc3ff0cfc00c03f0f3f3ffc
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffff8cff0ffccfe0ff83f2fff7c3230f8ffe
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 1320997557
noncomputable def c1861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf30f80cfff373cd3f37c32c3c7c3103c4cfc00c003cf3f03cd
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1861t⟩
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  decide +kernel
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 3880997557
noncomputable def c1862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc3e033fc323f37fcd00f83cd03c70f130c403033f3cfcf0c73cd
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1862t⟩
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  decide +kernel
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 7720997557
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff340ccd0cf34ff313f0c4f331003c4fffc3f3f0f3fc0fcc00030030c033303c3f0f031
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3333cc3cf03c3c3c3e00c3cc0cffffcbfcf2fcfcbff32ff0cbf332fc3c8303e
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 9000997557
noncomputable def c1864tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc4fffc3c0c433313cff00ffc000c0f0fc0cff03ffc
noncomputable def c1864tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff34f3cd03f343fcd03fc4f0cd0fcc4ff31003c433cd
noncomputable def c1864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1864tll c1864tlr
noncomputable def c1864trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff8fff2fffc8303e3cfcbf3f23c3cbf0f20cfc83ff2
noncomputable def c1864trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcff0f3c0fcf33f3c03cff003cc0cff033cc3cf
noncomputable def c1864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c1864trl c1864trr
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1864t⟩
theorem c1864tll_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tll.values = true := by
  decide +kernel
theorem c1864tlr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tlr.values = true := by
  decide +kernel
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1864tll c1864tlr (by decide +kernel) c1864tll_closed c1864tlr_closed
theorem c1864trl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trl.values = true := by
  decide +kernel
theorem c1864trr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trr.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c1864trl c1864trr (by decide +kernel) c1864trl_closed c1864trr_closed
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 14120997557
noncomputable def c1865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf0c40f1c3c4cfc00c0c3030f3cfc
noncomputable def c1865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30f803f03fffcd0f373cd3f37c32
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1865t⟩
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tl.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tr.values = true := by
  decide +kernel
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 16680997557
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff0c8fcdff34c3e0f340f1c3c7cfc00c0cfcf0c73cd
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 20520997557
noncomputable def c1867tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0cf34f3cd03fc4f031003c4f0cd3ffc00ff00ffc033f0000c0f0f03cfc0f0fc
noncomputable def c1867tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcffff0ffc03ff30ffc0fff303fc3ffef00fc303e3ff37f0320cffbc0ff
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1867t⟩
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tl.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tr.values = true := by
  decide +kernel
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 23080997557
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03203f34ffcd0cf340ff13c334f3cd3c0c40ffc0fff0f0fc000c00ff00cff000f1
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffcfff00ffcc0fff03ffc3ff0fff8303e0cff80ff20cfc8f3f23ffcbc03f
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 1321037557
noncomputable def c1869tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf031fc0c7c3f03c3f3f0fcf03c003f0000c3c030303c0c3f0
noncomputable def c1869tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0343ff13ffc7fff13cfc7f3f13c3c7f0f10cfc40ff1
noncomputable def c1869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1869tll c1869tlr
noncomputable def c1869trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffbf03e3c3fbf0fefcf37f032fc33433cd3cf34303e
noncomputable def c1869trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3c0f0f0fc3cff0f0cc3cf30ffcff8f00ffc03ff30f
noncomputable def c1869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c1869trl c1869trr
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1869t⟩
theorem c1869tll_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tll.values = true := by
  decide +kernel
theorem c1869tlr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tlr.values = true := by
  decide +kernel
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1869tll c1869tlr (by decide +kernel) c1869tll_closed c1869tlr_closed
theorem c1869trl_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869trl.values = true := by
  decide +kernel
theorem c1869trr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869trr.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c1869trl c1869trr (by decide +kernel) c1869trl_closed c1869trr_closed
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
