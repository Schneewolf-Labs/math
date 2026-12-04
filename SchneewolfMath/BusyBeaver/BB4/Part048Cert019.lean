import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c1886M : Machine 4 := unpackMachine4 1100788627
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc40ff1000c433f13cfc4f0fcfc3f3f000000003000fc0f033fc
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03cc03f33c33bf0ce303ccc00ef003b00323c0f7f03d003c830ce
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 1110388627
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfc3cf3f3cf0f0fc0ff0033c3300f00fc03c000000c000c03cc0
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3333bcce03c8f3dfcf40cef0f403d30f40313ff3ffc0fc433d
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 1113588627
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f0ffcfcf3fc0f0f0cfcf303f003303c000000c003c00fc0
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3383f3033bf3d03c8cce0cf4c3df0f43f100c433100f4f3d
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 1116788627
noncomputable def c1889tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3cc0ff00f000000c00f003f00
noncomputable def c1889tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f43f100f7ffc33f3cfc3ff0031
noncomputable def c1889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1889tll c1889tlr
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcce03cc0ce3c3bf0e333bc0e0038c0e0cc8f3dfcf403203c830e
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1889t⟩
theorem c1889tll_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tll.values = true := by
  decide +kernel
theorem c1889tlr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tlr.values = true := by
  decide +kernel
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1889tll c1889tlr (by decide +kernel) c1889tll_closed c1889tlr_closed
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 1126388627
noncomputable def c1890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0c3c0000c00f003c3c
noncomputable def c1890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303f8cfef3fbc3d0fc403d30f40f2
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1890t⟩
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tl.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tr.values = true := by
  decide +kernel
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 1129588627
noncomputable def c1891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f3f0ffcfff3c3c0000c00f000cfc
noncomputable def c1891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3f80f200f4c3df0f40fe
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1891t⟩
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tl.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tr.values = true := by
  decide +kernel
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 1142388627
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33f3cfcf0f0fc0ff03f3cf303f003303c000000c003c003c0
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333fbcfe03c8f3dfcf40fef0f403d30f4331fff00310fc433d
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 1145588627
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3dfff00310fc4cfcf3f3c000000c00f0f0ffc
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f3f3f83fe3ff83f203fbffd0ff4ffd03c8cfe
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 1148788627
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f100f4ffcfff0031f0f0cfc0000c00f003cfc
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe03f8cfef0f40f20fcbcfe
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 1094388647
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x73a60001a2405701519dc00000008a0400044e9281000aa89f291ce700029c400000000401d368000100000a0001420ae7000a9d4
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa89d20dce7005174e015c0555d38002aa377662ba6002ab14000015138201720546e75ce980006a973a6000a2d4ae7005174e
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43157) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1510014a89c0010000), (unpackWindows 6 3 5 0x1ce9b9ce2b9c02b80028000), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43157) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 1100788647
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f7b80f9bb92bae03e6ee5d7b80f9bb901760546a74000000a895bdf60002a75d7d8000ab500000008a06f7b8007de42bae0037790002aa27da400000000400002800050875ee001f79000044e9281
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xae9000dccb75dc001f32ef770007ccb000aa8d5db9d7b801576ebdee0055db80002a27483015c0546559d770000956bddc0002559d2900006aabba40000e0800001513822ba4002a518aeb801576e
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23355694025) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xa8800d0014a89c0038000), (unpackWindows 9 3 5 0x5ef775ee575cae95eee75dc02b80028000), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23355694025) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 1110388647
noncomputable def c1897tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cfc03cc0ff003000000c00f000f00
noncomputable def c1897tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f31fff0031f0c7cfc3cf3f3c33f0ffc
noncomputable def c1897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1897tll c1897tlr
noncomputable def c1897trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d30f7c3d3cf7ff1f3c43f13fc403d
noncomputable def c1897trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff38ccefff40f2033bcce
noncomputable def c1897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1897trl c1897trr
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1897t⟩
theorem c1897tll_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tll.values = true := by
  decide +kernel
theorem c1897tlr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tlr.values = true := by
  decide +kernel
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1897tll c1897tlr (by decide +kernel) c1897tll_closed c1897tlr_closed
theorem c1897trl_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897trl.values = true := by
  decide +kernel
theorem c1897trr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897trr.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1897trl c1897trr (by decide +kernel) c1897trl_closed c1897trr_closed
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 1113588647
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310fc4cfc0000c003c00ffc
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f3bffd0cf7f3df3f40f2
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 1116788647
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00c43f100f4cfc0000c003c00ffc
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33338fce03cc0f2f3f7ffd00c830e
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 1126388647
noncomputable def c1900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c43f13ff3ffc00c7c3c33f3c000000c0030f3cfc
noncomputable def c1900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcccfef3f8ffefff40f230f7c3df3f40fe
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1900t⟩
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tl.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tr.values = true := by
  decide +kernel
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 1129588647
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f303cbcfdfff4cfe00f40310fc4cfc0000c003ff3c3d
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 1142388647
noncomputable def c1902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc43f10ff0ffc00c43c03f00f000000c003300cfc
noncomputable def c1902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f303c8cfe0ffbcfd3ff7f3df0f433d33f7ffd
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1902t⟩
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tl.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tr.values = true := by
  decide +kernel
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 1145588647
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfe3ff80f20ff7ffd0fcbc3d0fc403d3ff00003000cfc00c7cfd
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 1148788647
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fe3ff83f2fff40f233fbc3d0fc403d3ff00003000cfc00c7cfd
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 1100788667
noncomputable def c1905tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a2540000002281000113a4a0654c8007eec000000004000028000508000aa89fa90bdc800deec
noncomputable def c1905tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa67a0002c7a9eb000038200000544e0bb2a00fbcf9953203edfd4bdc80fb7f5a4a803ef3e73db0000382
noncomputable def c1905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25368968409) c1905tll c1905tlr
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x953c001f76e99e8007ddbee7a001f76c0002a27483a4a8001fdbbb2a0007f6e2f6c003774fb2a1f6f9662f6c002a91a92a1f6f966952403ee8f805e8151b1eeda80001aabb9e8000b362f6403ee8f805e9f6f966
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2563827043102) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3ec0a8800d0014a89c0038000), (unpackWindows 13 3 5 0x4a9eee7b4cf405e97b995325edbb2a52542f652a480028000), c1905t⟩
theorem c1905tll_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tll.values = true := by
  decide +kernel
theorem c1905tlr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tlr.values = true := by
  decide +kernel
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25368968409) c1905tll c1905tlr (by decide +kernel) c1905tll_closed c1905tlr_closed
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2563827043102) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 1113588667
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffc00c43313300fc00000c003c00cfc
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0cef33bfce03cbc0e30f433d3cf7f0e
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 1116788667
noncomputable def c1907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200c43f100f4cfc0000c003c00ffc
noncomputable def c1907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f33bfce03ccf0e0038c0ef03bf0e
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1907t⟩
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tl.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tr.values = true := by
  decide +kernel
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 1129588667
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c310fc403d33f0ffc0000c00f000031
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcfe3ffbffef0f80fef3f7ffd03c8cfe
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 1142388667
noncomputable def c1909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f303cbc3ef3f80310fc4cfc0000c003ff003d
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1909t⟩
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  decide +kernel
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 1145588667
noncomputable def c1910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ffbffef0f8ffd03cbcfe00f40310fc4cfc0000c003ff0cfd
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1910t⟩
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  decide +kernel
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 1148788667
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefffbcfef0f8cfe0ff80f20fc403d3ff00003000cfc00c43f2
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 2371188687
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2f740035f5619b00097f5000133a4a0405801afcfc00000008a04000000a9952c2004bf3f219b0000eb42f74002ab3219b0000ea4000000004000028000508000aa99fa92108012fcfc
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x210825ff867000ad7fe1dc05825ff86784320026cfcb0c800db3f2c2097fe19c0002a67483017a054f47c05e81affea2c3204bff6a10c812ffdacdba000120fbaa80006ab
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1389442) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2a606bc097800d001400255338000), (unpackWindows 10 3 5 0x5e97ba8432586619b42102c2002c00028000), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1389442) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 3651188687
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffdf0ff40ffd00ff4c0fdf03f4c3fd000f4003103fc433fc0000030000fff3c03d
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf03f3c3fcf0cf3c0ff33c33cf3cf3ffc80ff20ffc833f2003c8f0f23cfc803f3
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 21571188687
noncomputable def c1914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff03c83f3f0fc0310fc4cfc0000c003ff003d
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1914t⟩
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  decide +kernel
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 25411188687
noncomputable def c1915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff00f40310fc4cfc0000c003ff00f2
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1915t⟩
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  decide +kernel
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
