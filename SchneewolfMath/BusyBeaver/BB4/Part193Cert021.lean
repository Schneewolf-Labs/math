import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c1854M : Machine 4 := unpackMachine4 15387511297
noncomputable def c1854tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff30c31f333ff03330fccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1854tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff4cfdf3f73fd03f4c3d3cf4cf103c70f13fc70fd
noncomputable def c1854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1854tll c1854tlr
noncomputable def c1854trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0effcb3f23fc800efccb3323ccbc32c0c8c320cc83f2
noncomputable def c1854trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fcfceff3b33f0f380cec338f0e0c3b30efc3b3ce
noncomputable def c1854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1854trl c1854trr
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1854t⟩
theorem c1854tll_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tll.values = true := by
  decide +kernel
theorem c1854tlr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tlr.values = true := by
  decide +kernel
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1854tll c1854tlr (by decide +kernel) c1854tll_closed c1854tlr_closed
theorem c1854trl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854trl.values = true := by
  decide +kernel
theorem c1854trr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854trr.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1854trl c1854trr (by decide +kernel) c1854trl_closed c1854trr_closed
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 15387519297
noncomputable def c1855t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f03ffc333200fc8c0cecc0c400f1000c0f0f00c33033fd
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1855t⟩
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855t.values = true := by
  decide +kernel
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 15518567297
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f10fc8c3100c0cccf3300f1
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcf03fc0c303ffc80cec33b303
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 15646567297
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff230c40f100c0cccf3330f1
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f030f0c300fcf03c338303cc0ff03
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 15774567297
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf1ccfc400f1cccc73f31cc3c43ccccc0c40c0c000c00c300c3333c31
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfcc03f03c0c3f03330fccfce00c0cccce00fc8c0ce30f383303
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 15966567297
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f2ccfc73ff1cc3c73f31003c73cf1cccc73c310ccc43ccc000c030cccc0c43f31
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cfccf3f030fc3f03300fccc3f00c0c00030300cc3ce03338ccce33f383303
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 16158567297
noncomputable def c1860t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f03cccc03f03f38c0ce0cf3833330ffc4f0f10cfc73031000c030cc003c403f2
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1860t⟩
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860t.values = true := by
  decide +kernel
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 15460967297
noncomputable def c1861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc3fb003ffcb3f23fc80fec3c4c3103c4ccc00c0c0cf3303f2
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1861t⟩
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  decide +kernel
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 15524967297
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c40f1c3c7ccc00c0c0c3330031
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0fec00fff20fcb3f23fc80fe
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 15652967297
noncomputable def c1863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc003c00c0fe3fcbff2c3f83f203c70f1f3300303030ccc30c73f2
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1863t⟩
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  decide +kernel
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 15844967297
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4ccc00c0c0cf033ccc
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33fbcfec00c0fecfc8ff2ffcb0fe
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 15972967297
noncomputable def c1865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff203c70f10fcbccc30c7c0c00c0c0c3333c31
noncomputable def c1865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0300ff03ff3fb00303fb0fe33f8c03
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1865t⟩
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tl.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tr.values = true := by
  decide +kernel
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 16164967297
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc3fb033ffcb3f23fc80fec3c4c3103c4ccc00c0c0cf3303f2
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 16292967297
noncomputable def c1867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1c3c7ccc00c0c0c3330c31
noncomputable def c1867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc33f0cf0fe3fcbff203fb033
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1867t⟩
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  decide +kernel
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 16484967297
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f133c7cf1f330c3100c0c0c33300f1
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcffefffb033c3f83fe3fcbff203fb3fe
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 16548967297
noncomputable def c1869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf230c40f1c3c4ccc00c0c0cf033ccc
noncomputable def c1869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0fec0cfff20fcb3f23fc80fe
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1869t⟩
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  decide +kernel
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 15400191297
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f13037ccc00c0c303330c31
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f00f80fec3f8ff2c0c83f2cfcbff2
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 15400231297
noncomputable def c1871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc0fec3f803e3fcbff2c0f83f2c3c4c0d30c40303333ccc03c73f2
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1871t⟩
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  decide +kernel
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 15400239297
noncomputable def c1872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc3f803fffcb3f23fc80fe30340f1c3c7ccc00c0ccc30c43f2
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1872t⟩
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  decide +kernel
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 15400263297
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c70f130f4c3100c0cccf333c31
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccfef3f80fecfc8ff2ffcb0fe
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 15400271297
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f40f1c3c4c3df330c3100c3c303333c31
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0fc0fec3f8cfe3fcbff2f0c83f2cfcbc3e
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 15400295297
noncomputable def c1875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c4ccc00c00ccc333ccc
noncomputable def c1875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0fe00ffff20fcb3f23fc80fe
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1875t⟩
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tl.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tr.values = true := by
  decide +kernel
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 15400303297
noncomputable def c1876tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c4fcc00c0cccf333fcc
noncomputable def c1876tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f4c3dcfc4ff1ffc40fd
noncomputable def c1876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1876tll c1876tlr
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcffe0ffb3fefff80fe3fcbff20fcb3fd3ff7ffdcfcb0fe
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1876t⟩
theorem c1876tll_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tll.values = true := by
  decide +kernel
theorem c1876tlr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tlr.values = true := by
  decide +kernel
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1876tll c1876tlr (by decide +kernel) c1876tll_closed c1876tlr_closed
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 15400311297
noncomputable def c1877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb03fffcb3f23fc80fe30f40f1c3c7ccc00c0ccc30c43f2
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1877t⟩
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  decide +kernel
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 15400319297
noncomputable def c1878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fc0fe3fcbff2c3f83f2c3c4c3d30c40303333ccc03c73f2
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1878t⟩
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  decide +kernel
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 15403391297
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0f13337ccdf330c3100c3c3033300f1
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f80fec3fbff20fcb3f23fcb03e
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 15403399297
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13337ccc00c3c303330c31
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc0fec3fbff20fcb3f23fc8c3e
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 15403439297
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f2f337cf13337c32c3c4c3103c4ccc00c3c30f330cf1
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3fc0fcffefff833f0ff8cfef3f80fe30fbc3ec3fb3fe
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 15403463297
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f1c3c7c3df330c3100c3c303333c31
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0fc0fec3f8cfeffc8c3e0fcb3f23fcbc3e
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 15403471297
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f7ccc00c3c303330c31
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff0f80fec3fbff20fcb3f23fc8c3e
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 15403479297
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0c80f1c3c4cfdf330c3100c3c303333c31
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ff0ff0fe33fbcfe30fbc3ecfc8ff2ffc80fe
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 15403495297
noncomputable def c1885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4c3d30c4fccff300f10f30cccf3300cc00c3c30c3333cc
noncomputable def c1885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f03fb0fec0fcff2ffc83f2f3f7c32cfc8c3e
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1885t⟩
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tl.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tr.values = true := by
  decide +kernel
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 15403503297
noncomputable def c1886tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4c3103c70f1f330fcc00c3c303333fcc
noncomputable def c1886tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fd3fc7ff130f70fd
noncomputable def c1886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1886tll c1886tlr
noncomputable def c1886trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfeffc8c3ef0fb3f2fff7c320fc8ff2
noncomputable def c1886trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffffb03fc3ff3fe33fbcfe0ff8ffe
noncomputable def c1886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1886trl c1886trr
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1886t⟩
theorem c1886tll_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tll.values = true := by
  decide +kernel
theorem c1886tlr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tlr.values = true := by
  decide +kernel
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1886tll c1886tlr (by decide +kernel) c1886tll_closed c1886tlr_closed
theorem c1886trl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886trl.values = true := by
  decide +kernel
theorem c1886trr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886trr.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1886trl c1886trr (by decide +kernel) c1886trl_closed c1886trr_closed
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 15403511297
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f233f7cfdf0c8c3103c4ccc00c3c30f3330f1
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb03f0ffb3fe3ffb0fe33fbc3effc8c3e03fbcfe
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 15403519297
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fcb0f133f7cfdf330c3100c3c3033300f1
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff03fb0fe3fcbff230fb03f
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 15406567297
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203c70f10fc8c3100c0cccf333c31
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30fccfeffc80fec3fbcfe
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 15412975297
noncomputable def c1890tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x66cbdf9621ba85460946ea9f17601ba95c5d8000e9f176019b0546588007c5da17003854604c66c003895001c00ca140000000c01b300003000071514ca00395c5d80
noncomputable def c1890tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x206f1767a9899465bec606c00d5310004533874001f94e1d000c5d5ce6224000501000003140401ef7e5a06eabdf82519b317629c289000140606c000c15
noncomputable def c1890tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 989323412) c1890tll c1890tlr
noncomputable def c1890trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xb2296f7d987a25bdf661ca00544980003147020007571c0ac88015126899767b316264356cc5a190d5b31606d196abd8997e5bec6865f96fb181b7e5aaf6865d9ecc5
noncomputable def c1890trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0xe825bdb7faa096f6dfec8a7c5977b2257165dc7a15c59771e89f165dec8800090f3a00056d1ea81d9f16eaa00d5c5b8e81d9f16e1ca000243ea80015b47
noncomputable def c1890tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 62280528238) c1890trl c1890trr
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 173494857649) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 6 0x9f157196f7677e5465bdfc5d0d5151005003000), (unpackWindows 13 2 6 0x66c6ea1e8b22aa03a081ba1989900e1ca007000), c1890t⟩
theorem c1890tll_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tll.values = true := by
  decide +kernel
theorem c1890tlr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tlr.values = true := by
  decide +kernel
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 989323412) c1890tll c1890tlr (by decide +kernel) c1890tll_closed c1890tlr_closed
theorem c1890trl_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890trl.values = true := by
  decide +kernel
theorem c1890trr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890trr.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 62280528238) c1890trl c1890trr (by decide +kernel) c1890trl_closed c1890trr_closed
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 173494857649) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 15412991297
noncomputable def c1891tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3333ccccfc0ff0ffc0cf0f3c00f000c0c30c3c03f0
noncomputable def c1891tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130343f1cfc4ff130c40f1cf30fccff330f1
noncomputable def c1891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1891tll c1891tlr
noncomputable def c1891trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc803e0fcb3f23fc8fcdff343cdc334ccdcf37032
noncomputable def c1891trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ffcff8ffe03fb0fe0ffbffe
noncomputable def c1891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1891trl c1891trr
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1891t⟩
theorem c1891tll_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tll.values = true := by
  decide +kernel
theorem c1891tlr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tlr.values = true := by
  decide +kernel
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1891tll c1891tlr (by decide +kernel) c1891tll_closed c1891tlr_closed
theorem c1891trl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891trl.values = true := by
  decide +kernel
theorem c1891trr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891trr.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1891trl c1891trr (by decide +kernel) c1891trl_closed c1891trr_closed
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 15412999297
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f00ffc0fcd00fc8c0fecc0c400f1000c033f00c33030cd
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 15413015297
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43ccccc0c43ff0000c00f300cfc030cc
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cfccffe300fc03f2ccfc73ff103f34c0fe
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 15413031297
noncomputable def c1894tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ccf3303ccc333ff00330ccccfc3cf00fc30f000c00f033c0ff0
noncomputable def c1894tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd3034ff1ffc4f0d0fc70f133c4f31ff30c3103c73f1
noncomputable def c1894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1894tll c1894tlr
noncomputable def c1894trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e0cfb33e00f8ff2ffcb03e0fc8f32fcc83323f37fcdcccb3f2
noncomputable def c1894trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00fcffefff83fe03fb0fecffb03f
noncomputable def c1894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1894trl c1894trr
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1894t⟩
theorem c1894tll_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tll.values = true := by
  decide +kernel
theorem c1894tlr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tlr.values = true := by
  decide +kernel
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1894tll c1894tlr (by decide +kernel) c1894tll_closed c1894tlr_closed
theorem c1894trl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894trl.values = true := by
  decide +kernel
theorem c1894trr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894trr.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1894trl c1894trr (by decide +kernel) c1894trl_closed c1894trr_closed
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 15413063297
noncomputable def c1895tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33ccc0f333cc3fc3ff000c03f0cfc0ccc
noncomputable def c1895tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ff130f7c3d0fc73f1f0c40f1c3c4ff1
noncomputable def c1895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1895tll c1895tlr
noncomputable def c1895trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8ff2ffc80fefff43f20ff73fd3ff73f2
noncomputable def c1895trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3ffbffef3f83fecffb03f
noncomputable def c1895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1895trl c1895trr
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1895t⟩
theorem c1895tll_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tll.values = true := by
  decide +kernel
theorem c1895tlr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tlr.values = true := by
  decide +kernel
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1895tll c1895tlr (by decide +kernel) c1895tll_closed c1895tlr_closed
theorem c1895trl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trl.values = true := by
  decide +kernel
theorem c1895trr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trr.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1895trl c1895trr (by decide +kernel) c1895trl_closed c1895trr_closed
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 15413071297
noncomputable def c1896tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f30cccf3303cccfc0ff000c3c300fc3ff0
noncomputable def c1896tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ff130f4cfd0fc73f130c40f1c3c4ff1
noncomputable def c1896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1896tll c1896tlr
noncomputable def c1896trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec3f8ff2ffcbc3ef0c83f2cff4ffdfff73f2
noncomputable def c1896trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3ffbffef3f83fecffb03f
noncomputable def c1896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1896trl c1896trr
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1896t⟩
theorem c1896tll_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tll.values = true := by
  decide +kernel
theorem c1896tlr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tlr.values = true := by
  decide +kernel
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1896tll c1896tlr (by decide +kernel) c1896tll_closed c1896tlr_closed
theorem c1896trl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896trl.values = true := by
  decide +kernel
theorem c1896trr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896trr.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1896trl c1896trr (by decide +kernel) c1896trl_closed c1896trr_closed
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 15413095297
noncomputable def c1897tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333ccc3fc3ff000c03f0cfc00cc
noncomputable def c1897tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73f13fc7ff103c70f13f33fcc30c43f1
noncomputable def c1897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1897tll c1897tlr
noncomputable def c1897trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8ff2ffc80fefff43f20ff73fd3ff73f2
noncomputable def c1897trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03fcff8ffefffb03f
noncomputable def c1897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1897trl c1897trr
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1897t⟩
theorem c1897tll_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tll.values = true := by
  decide +kernel
theorem c1897tlr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tlr.values = true := by
  decide +kernel
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1897tll c1897tlr (by decide +kernel) c1897tll_closed c1897tlr_closed
theorem c1897trl_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897trl.values = true := by
  decide +kernel
theorem c1897trr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897trr.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1897trl c1897trr (by decide +kernel) c1897trl_closed c1897trr_closed
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 15413103297
noncomputable def c1898tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33ccc0f333cc3fc3ff000c03f0cfc0ccc
noncomputable def c1898tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc7ff130f43f130c40f1c3c73f1
noncomputable def c1898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1898tll c1898tlr
noncomputable def c1898trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb3f23fcbff23ff7ffd33f43fdcff43f2
noncomputable def c1898trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fffffe0ffb3fe3ffb03f
noncomputable def c1898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1898trl c1898trr
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1898t⟩
theorem c1898tll_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tll.values = true := by
  decide +kernel
theorem c1898tlr_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tlr.values = true := by
  decide +kernel
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1898tll c1898tlr (by decide +kernel) c1898tll_closed c1898tlr_closed
theorem c1898trl_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898trl.values = true := by
  decide +kernel
theorem c1898trr_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898trr.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1898trl c1898trr (by decide +kernel) c1898trl_closed c1898trr_closed
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 15413111297
noncomputable def c1899tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc3333ccc0f30ff000c03f0cfc3ff0
noncomputable def c1899tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dcfc4ff1ffc70f1ff30c3103c43f1
noncomputable def c1899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1899tll c1899tlr
noncomputable def c1899trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfecfc8ff2ffcbffd0ff73fd3ff43f2
noncomputable def c1899trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fffffe0ffb3fe3ffb03f
noncomputable def c1899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1899trl c1899trr
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1899t⟩
theorem c1899tll_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tll.values = true := by
  decide +kernel
theorem c1899tlr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tlr.values = true := by
  decide +kernel
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1899tll c1899tlr (by decide +kernel) c1899tll_closed c1899tlr_closed
theorem c1899trl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899trl.values = true := by
  decide +kernel
theorem c1899trr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899trr.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1899trl c1899trr (by decide +kernel) c1899trl_closed c1899trr_closed
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 15416175297
noncomputable def c1900tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1cc2400000050145a309000000140587987834e12d85c00731e0d384b6170c7987834e12d85c1cc74e0000056211e61154000584c2c1cc75500016130b000001c00000cc140000000000000c01531d380000003000000071612d73051e6116800000cc4c
noncomputable def c1900tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x75531d0000034ce4731e61384b5de457984550034e12cc4731d5400d384b3145531d0000034ce401cc74000584e2d0000070001612cc5154c74000000e150000000000031404000000584b5c50175531d0000003855e61168000584b31
noncomputable def c1900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2105859711185192193) c1900tll c1900tlr
noncomputable def c1900trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xc7984434e12d75661e6110d384b5d5801cc7401612d53a0001cc0000058499845a3000001612631d398000005851800000000031470200000084b5c51c08c7984400034da851cc74e0001612d84000731384b5de7561e6110000d36a1400000001612d71e
noncomputable def c1900trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x61154c000005761cc75530000015d871cc7980034e144bde61e6000d38512f0001cc00584b757c00073000000090f61168c000000243d84553000034e17631e61100584b55a987984401612d56a31d54c0000d385d8c74e60000001117
noncomputable def c1900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8100391234492246) c1900trl c1900trr
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2189283865384050245) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x34e10001611612d70000d30d384b00584b000005000003000000), (unpackWindows 21 4 6 0x61e61e31e61e00731e75531d45531d00731d79845a7987981cc79831d3981cc75579845561e61131e6111cc74e61168c31d54c61154c0001cc000007000000), c1900t⟩
theorem c1900tll_closed : every (GhostNGram.checkLocal c1900M c1900S 3) c1900tll.values = true := by
  decide +kernel
theorem c1900tlr_closed : every (GhostNGram.checkLocal c1900M c1900S 3) c1900tlr.values = true := by
  decide +kernel
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 3) c1900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2105859711185192193) c1900tll c1900tlr (by decide +kernel) c1900tll_closed c1900tlr_closed
theorem c1900trl_closed : every (GhostNGram.checkLocal c1900M c1900S 3) c1900trl.values = true := by
  decide +kernel
theorem c1900trr_closed : every (GhostNGram.checkLocal c1900M c1900S 3) c1900trr.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 3) c1900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8100391234492246) c1900trl c1900trr (by decide +kernel) c1900trl_closed c1900trr_closed
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 3) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2189283865384050245) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 15416191297
noncomputable def c1901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ff30c3103c7ccc00c0c303330fcc
noncomputable def c1901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30340cdc334ff1f3c43f1cfc7ff1
noncomputable def c1901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1901tll c1901tlr
noncomputable def c1901trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ecfc8ff2ffcb032cf34fcdff343f2
noncomputable def c1901trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffffb03fc3ff3fe03fb0fe0ff8ffe
noncomputable def c1901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1901trl c1901trr
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1901t⟩
theorem c1901tll_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tll.values = true := by
  decide +kernel
theorem c1901tlr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tlr.values = true := by
  decide +kernel
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1901tll c1901tlr (by decide +kernel) c1901tll_closed c1901tlr_closed
theorem c1901trl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901trl.values = true := by
  decide +kernel
theorem c1901trr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901trr.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1901trl c1901trr (by decide +kernel) c1901trl_closed c1901trr_closed
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 15416223297
noncomputable def c1902tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc400f10f0c73c31cccc43fcc0c0c43ccc000c030cc0cf333031
noncomputable def c1902tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0dcf0373ff130037300dccfc40ff1cf3c403f10cfc43ff1
noncomputable def c1902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1902tll c1902tlr
noncomputable def c1902trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe303fb3fcd00fc80ff2cc3373ccdccc34cf0dcfc3733cd
noncomputable def c1902trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffccf3f303fcccff300fccc3f30ff80ffe33ff8c33f
noncomputable def c1902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c1902trl c1902trr
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1902t⟩
theorem c1902tll_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tll.values = true := by
  decide +kernel
theorem c1902tlr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tlr.values = true := by
  decide +kernel
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1902tll c1902tlr (by decide +kernel) c1902tll_closed c1902tlr_closed
theorem c1902trl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trl.values = true := by
  decide +kernel
theorem c1902trr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trr.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c1902trl c1902trr (by decide +kernel) c1902trl_closed c1902trr_closed
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 15416231297
noncomputable def c1903tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4c313f33fcc3cc7ff03333cf000c0cf03fc3ccc
noncomputable def c1903tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343cd03370cd3337ff130373f1f3c43f13fc4f0d
noncomputable def c1903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1903tll c1903tlr
noncomputable def c1903trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e0cfbff2cfc8ff200f8f32fcc83323f37fcdccc83f2
noncomputable def c1903trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3fffffb03fccfc3fecff80fe3cfbf3ec3f8ffe
noncomputable def c1903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1903trl c1903trr
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1903t⟩
theorem c1903tll_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tll.values = true := by
  decide +kernel
theorem c1903tlr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tlr.values = true := by
  decide +kernel
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1903tll c1903tlr (by decide +kernel) c1903tll_closed c1903tlr_closed
theorem c1903trl_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903trl.values = true := by
  decide +kernel
theorem c1903trr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903trr.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1903trl c1903trr (by decide +kernel) c1903trl_closed c1903trr_closed
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 15416239297
noncomputable def c1904tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc03730cd0ffc733f103fc73ff1cc3c73031003c433cc000c030cc0ff3033f1
noncomputable def c1904tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffccf3f300fcc33f303fcc3fe03ff80ff2cff3403f2303f8cffe
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1904t⟩
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tl.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tr.values = true := by
  decide +kernel
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 15416263297
noncomputable def c1905tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4fcc00c0cccf333fcc
noncomputable def c1905tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f4c3dcfc4ff1ffc7c3d
noncomputable def c1905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1905tll c1905tlr
noncomputable def c1905trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fbff203fb3f23ff7ffd0fc8ff2
noncomputable def c1905trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffef3f83fecffbffe
noncomputable def c1905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1905trl c1905trr
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1905t⟩
theorem c1905tll_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tll.values = true := by
  decide +kernel
theorem c1905tlr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tlr.values = true := by
  decide +kernel
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1905tll c1905tlr (by decide +kernel) c1905tll_closed c1905tlr_closed
theorem c1905trl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905trl.values = true := by
  decide +kernel
theorem c1905trr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905trr.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1905trl c1905trr (by decide +kernel) c1905trl_closed c1905trr_closed
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 15416271297
noncomputable def c1906tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ff30c3103c7ccc00c3c303330fcc
noncomputable def c1906tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff4c3dcfc4ff1ffc4cfd
noncomputable def c1906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1906tll c1906tlr
noncomputable def c1906trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30feffcbc3e03fb3f2fff7c320fc8ff2
noncomputable def c1906trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffef3f83fecffbffe
noncomputable def c1906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1906trl c1906trr
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1906t⟩
theorem c1906tll_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tll.values = true := by
  decide +kernel
theorem c1906tlr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tlr.values = true := by
  decide +kernel
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1906tll c1906tlr (by decide +kernel) c1906tll_closed c1906tlr_closed
theorem c1906trl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906trl.values = true := by
  decide +kernel
theorem c1906trr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906trr.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1906trl c1906trr (by decide +kernel) c1906trl_closed c1906trr_closed
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 15416295297
noncomputable def c1907tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333ccc3fc3ff000c03f0cfc00cc
noncomputable def c1907tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73f13fc7ff103c70f13f33fcc30c43f1
noncomputable def c1907tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1907tll c1907tlr
noncomputable def c1907trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8ff2ffc80fefff43f20ff73fd3ff73f2
noncomputable def c1907trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03fcff8ffefffb03f
noncomputable def c1907tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1907trl c1907trr
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1907t⟩
theorem c1907tll_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tll.values = true := by
  decide +kernel
theorem c1907tlr_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tlr.values = true := by
  decide +kernel
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1907tll c1907tlr (by decide +kernel) c1907tll_closed c1907tlr_closed
theorem c1907trl_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907trl.values = true := by
  decide +kernel
theorem c1907trr_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907trr.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1907trl c1907trr (by decide +kernel) c1907trl_closed c1907trr_closed
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 15416303297
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40fdc3f7ff1cfc4ff130f70f130c40f13f300303333cccff303f1
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcffe0ffb3fefff80fe3fcbff20fcb3fd3ff7ffdcfcb0fe
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 15416311297
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd30f4cfd3fc43f1cfc7ff103c7fcc30c7ccc00c0ccc3f330f1
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3ff83fecffbffe03f8ff2ffc83f23ff7ffdcfcb0fe
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 15416319297
noncomputable def c1910tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f433f103fc7303d0ff333031000c030cc0cf3000f1
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff300fcc0ff30ffcc0fecfff403f203fc80ffe
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1910t⟩
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tl.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 15419367297
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fec0ffff2cfc8ff203f80f1c3c7ccc00c0ccc30c43f2
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 15486567297
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f1c3c43f23333ccc00c00ccc330c31
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3f0ffc300fc3c3ffc80fec3fb3c3
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 15614567297
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f10fc8c3100c0cccf3300f1
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcfc3ff0c3c3ffc80fec3fb3c3
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 15806567297
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f1cc0c400f1033c430cc000c00f3003c303ccc
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f03f0c3fc3300fc03c300fc8c0fe33ff833c3
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 15998567297
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f2303f83ff10cfc733f1cffc73c31cfcc43ccc000c030cccc0c400f1
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfccf3f0ff0cc03f330fc0f030cf0c000303ff8cffe0300c0fc3
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 16126567297
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f10fc8c3100c0cccf3300f1
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcff3ffcc3f3ffc80fec3fb3f3
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 16705775297
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff2000f3f230c83f23fc8ccd03c70f13330030f0c300cf333ccd
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 16769775297
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333403103c70f13030ccc00c3c30c033ccc
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffff2000f0030fcb3f230c80f2c3c8ff2
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 16833775297
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ccc03c70f1003300c00c0c30f0c0ccc
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffc800330c83f23337ccd00cb3f2
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 16897775297
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff2000f3f230c83f23fc8ccd03c70f13330030f0c300cf333ccd
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 17153775297
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc337ccc03c70f1003300c00c0c30f0c0ccc
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffc800330c83f2f334032c0cb3f2
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 17217775297
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb0f13337ccd3333ccc00c3c30c0300f1
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0300ff03f000f003cfc8ff2ffc8c03
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 17345775297
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ccc03c70f1003300c00c0c30f0c0ccc
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff200cc3f23337ccd30cb3f2
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 17473775297
noncomputable def c1924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff200cf3f230c83f23fc8ccd03c70f13330030f0c300cf333ccd
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1924t⟩
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  decide +kernel
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 17537775297
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334ccc00c3c30c033ccc
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc33f0cfff20fcb3f23fc8033
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 17729775297
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff200cf3f230c83f23fc8ccd03c70f13330030f0c300cf333ccd
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 17793775297
noncomputable def c1927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337ccc03c70f13033c0c00c3c30c030ccc
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fcff2ffc8033f3c83f203cb0f233cb3f2
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1927t⟩
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 16705783297
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d3333ccc00c3c303030031
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff2c00c3f230c80f2c3cb3f2
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 16769783297
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d3333ccc00c3c303030031
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff2c00c3f230c80f2c3cb3f2
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 16833783297
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f03fcfc8ff2ffc80f2c3c80323337ccd30c83f2
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 16897783297
noncomputable def c1931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d3333ccc00c3c303030031
noncomputable def c1931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffff2000f0030fcb3f230c80f2c3c8ff2
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1931t⟩
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tl.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tr.values = true := by
  decide +kernel
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 17025783297
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0ff3f23fcbff203cb0f23337ccd30c83f2
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 17153783297
noncomputable def c1933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d3333ccc00c3c303030031
noncomputable def c1933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffcb003c3c83f230cbc3203cb3f2
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1933t⟩
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tl.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tr.values = true := by
  decide +kernel
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 17217783297
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8ccdc3c700df337ccc00c4c0c00c3c3033300f1
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff00c03fc0ffff2c00f3f2c3c83f23fc8c03
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 17345783297
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ff3f23fcbff203cb0f23337ccd30c83f2
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 17473783297
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d3333ccc00c3c303030031
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff2c0cc3f230c80f2c3cb3f2
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 17537783297
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f1c3c700d3333ccc00c3c303030031
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff03330cfc33cfc8ff203cb0f20fcbff2
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 17665783297
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd00340f1c3c700df330c0c3330cf000c3c30f3c0031
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf03f3fc83f2cfcbff203cbfcd30cb3cdf3343cd3f370f2
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 17793783297
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d333403103c70f1f030ccc00c3c303033ccc
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ff3f23fcbff233cbcf230c80f2c3c83f2
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 16644991297
noncomputable def c1940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffcb00ecfc8c320fc8ff233340f1c3c4ccc00c3c30f333ccd
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1940t⟩
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  decide +kernel
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 16651391297
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd3333ccc00c0c30f0c00f1
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc800ec03b3f200c8c320fc8ff2
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 16667391297
noncomputable def c1942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff2c03b3f2f0c83f23fcbccdc3c4ccdf330030f0c0ccc03c4c32
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1942t⟩
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  decide +kernel
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 16676991297
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334ccc00c0c30f0c3ccc
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc803ec0fb3f2f334c320fc8ff2
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 16680191297
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccdc3c4c0d0337ccc30c7c3000c0c3033300f1
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec0fc03ec0f80fecfc8ff2c0c8c320fcbff2
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 16683391297
noncomputable def c1945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffcb03ecfc8c320fc8ff233340f1c3c4ccc00c3c30f333ccd
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1945t⟩
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  decide +kernel
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 16692991297
noncomputable def c1946tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3333cccffc00ccc3303f0cfc0cf000c3c30f3c0ff0
noncomputable def c1946tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3373f13fc7ff103c70f1cf30fccff303f1
noncomputable def c1946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1946tll c1946tlr
noncomputable def c1946trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03f8ff2ffcb03e30c83f2cf34fcdff373f2
noncomputable def c1946trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3ffbffe33f83fecff803f
noncomputable def c1946tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1946trl c1946trr
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1946t⟩
theorem c1946tll_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tll.values = true := by
  decide +kernel
theorem c1946tlr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tlr.values = true := by
  decide +kernel
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1946tll c1946tlr (by decide +kernel) c1946tll_closed c1946tlr_closed
theorem c1946trl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946trl.values = true := by
  decide +kernel
theorem c1946trr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946trr.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1946trl c1946trr (by decide +kernel) c1946trl_closed c1946trr_closed
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 16696191297
noncomputable def c1947tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f330fcc00c3c303333fcc
noncomputable def c1947tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f340cdcfc4ff1ffc70cd
noncomputable def c1947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1947tll c1947tlr
noncomputable def c1947trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3effc803ec0fb3f2ff34c320fc8ff2
noncomputable def c1947trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffffb03fc3ff3fec3f8cfe0ff8ffe
noncomputable def c1947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1947trl c1947trr
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1947t⟩
theorem c1947tll_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tll.values = true := by
  decide +kernel
theorem c1947tlr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tlr.values = true := by
  decide +kernel
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1947tll c1947tlr (by decide +kernel) c1947tll_closed c1947tlr_closed
theorem c1947trl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947trl.values = true := by
  decide +kernel
theorem c1947trr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947trr.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1947trl c1947trr (by decide +kernel) c1947trl_closed c1947trr_closed
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 16641799297
noncomputable def c1948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcb03fcfc8c320fc8ff233340f1c3c4ccc00c3c30f333ccd
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1948t⟩
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  decide +kernel
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 16705815297
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7f0c3333ccc0c3330c00c3c300030f0c
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc003030f0c3cfc8ff2f334c320fcbff2
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 16769815297
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f1c03c4c0f1fc33330cc3c33000f1f0c33030c30c30f030000c3003000c3030cc
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03fc030cc03ffcfcb33f23cfc800c3f0fcb03f230fcb30320c33730cd00fc833f2
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 16897815297
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cccf3300f1cc30f0c00c3c300c33f0c
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0c3c30c03fcfc8ff2f334c320fcbff2
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 17153815297
noncomputable def c1952tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfbde1b00f05ef78b4c82e63de10d20b9ef78434000e3de1b00003b70381401e001e38b000061b8180000000006020b38000180000e000e0500786f78e2c
noncomputable def c1952tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf058003c1d0001bc37075737ef7bdd00000000ca0400037032815cde3def7420b7ef7bdd05cde01ef7420b78f7bdd03c1e3def740f07ef7bdd0
noncomputable def c1952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032805432784) c1952tll c1952tlr
noncomputable def c1952trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf05ef747da3c17bc36788000606538282e63dd1e8a0b9ef747a282e7bdef0f4f05800038282e63def0f4f05ef7bc3d01e1bdef0f40000065382
noncomputable def c1952trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20bb6f7ba633c39bdee98e0bb0f7ba633c383dee98d7346f7ba633c38000e98d734007ba6301e1bdd1fc8078000058f01e186e163d7340f7ba63
noncomputable def c1952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32212731890) c1952trl c1952trr
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32212761661) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x37bd8f7b00f7bde07bc61b8de1adc0c0018000), (unpackWindows 5 3 5 0x417301e0782c0038000), c1952t⟩
theorem c1952tll_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tll.values = true := by
  decide +kernel
theorem c1952tlr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tlr.values = true := by
  decide +kernel
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032805432784) c1952tll c1952tlr (by decide +kernel) c1952tll_closed c1952tlr_closed
theorem c1952trl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952trl.values = true := by
  decide +kernel
theorem c1952trr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952trr.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32212731890) c1952trl c1952trr (by decide +kernel) c1952trl_closed c1952trr_closed
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32212761661) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 17217815297
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xee5800038200000194e0800a8e179650000000ca04ee5800391d002b785e59415c8070bb005730bc2ec0003800371400000000601cb3800018001dc01cb4b000042f2d54
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77007066b00010bc19ac00d0e1784b000e38318eceed000384b0035785e12c0005e0c40301dc000163c0003108403002b78332c800021084030001062100c000418ca9f
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2833304754) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1785c70bc2f000e178307064188621084200018000), (unpackWindows 5 3 5 0x1501dc772c0038000), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2833304754) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 17537815297
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f13334cccf3300f1cc30f0c00c3c300c33f0c
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f3c3cf03fcfc8ff230cbc320fcbff2
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 17793815297
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cccf3300f1cc30f0c00c3c300c33f0c
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc80f3c3cf3f2f334c320fc8ff2
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
