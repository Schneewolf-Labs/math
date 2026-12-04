import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c3376M : Machine 4 := unpackMachine4 1310623457
noncomputable def c3376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc7f3100c7c3103c4f3c33f03f000c00f030f0ffc
noncomputable def c3376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3830f03c83f2333bf0df337c0d0034c0d3c37fcd
noncomputable def c3376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3376tl c3376tr
noncomputable def c3376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3376t⟩
theorem c3376tl_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376tl.values = true := by
  decide +kernel
theorem c3376tr_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376tr.values = true := by
  decide +kernel
theorem c3376t_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3376tl c3376tr (by decide +kernel) c3376tl_closed c3376tr_closed
noncomputable def c3376 : VerifiedNonhalting4 := ⟨c3376M,
  GhostNGram.check_neverHalts c3376M c3376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3376t_closed)⟩
noncomputable def c3377M : Machine 4 := unpackMachine4 2590623457
noncomputable def c3377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0c3c0f23037c0d0fcbc3103c4cfc00c0c3c00c400d
noncomputable def c3377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3377t⟩
theorem c3377t_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377t.values = true := by
  decide +kernel
noncomputable def c3377 : VerifiedNonhalting4 := ⟨c3377M,
  GhostNGram.check_neverHalts c3377M c3377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3377t_closed)⟩
noncomputable def c3378M : Machine 4 := unpackMachine4 3870623457
noncomputable def c3378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0c3c0f23037c0d0fcbc3103c4cfc00c0c3c00c400d
noncomputable def c3378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3378t⟩
theorem c3378t_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378t.values = true := by
  decide +kernel
noncomputable def c3378 : VerifiedNonhalting4 := ⟨c3378M,
  GhostNGram.check_neverHalts c3378M c3378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3378t_closed)⟩
noncomputable def c3379M : Machine 4 := unpackMachine4 7710623457
noncomputable def c3379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f133f0ffc00c0c3c3cf0031
noncomputable def c3379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0c3c0f20fc8ccefc37ccd3037c0d3c37fcd
noncomputable def c3379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3379tl c3379tr
noncomputable def c3379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3379t⟩
theorem c3379tl_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tl.values = true := by
  decide +kernel
theorem c3379tr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tr.values = true := by
  decide +kernel
theorem c3379t_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3379tl c3379tr (by decide +kernel) c3379tl_closed c3379tr_closed
noncomputable def c3379 : VerifiedNonhalting4 := ⟨c3379M,
  GhostNGram.check_neverHalts c3379M c3379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3379t_closed)⟩
noncomputable def c3380M : Machine 4 := unpackMachine4 8990623457
noncomputable def c3380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f133f0ffc00c0c3c3cf0031
noncomputable def c3380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0c3c0f20fc8ccefc37ccd3037c0d3c37fcd
noncomputable def c3380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3380tl c3380tr
noncomputable def c3380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3380t⟩
theorem c3380tl_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380tl.values = true := by
  decide +kernel
theorem c3380tr_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380tr.values = true := by
  decide +kernel
theorem c3380t_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3380tl c3380tr (by decide +kernel) c3380tl_closed c3380tr_closed
noncomputable def c3380 : VerifiedNonhalting4 := ⟨c3380M,
  GhostNGram.check_neverHalts c3380M c3380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3380t_closed)⟩
noncomputable def c3381M : Machine 4 := unpackMachine4 10270623457
noncomputable def c3381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c7ff1fcc7c310cc40f13ff0f3c33f0f3000c0c3030f0031
noncomputable def c3381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0c3c3f200c80f233380cdf334f0d3037c0dfc37fcd
noncomputable def c3381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3381tl c3381tr
noncomputable def c3381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3381t⟩
theorem c3381tl_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381tl.values = true := by
  decide +kernel
theorem c3381tr_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381tr.values = true := by
  decide +kernel
theorem c3381t_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3381tl c3381tr (by decide +kernel) c3381tl_closed c3381tr_closed
noncomputable def c3381 : VerifiedNonhalting4 := ⟨c3381M,
  GhostNGram.check_neverHalts c3381M c3381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3381t_closed)⟩
noncomputable def c3382M : Machine 4 := unpackMachine4 14110623457
noncomputable def c3382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1f3c433100c7c31fcc4f3c33f0ff000c0cf030f0ffc
noncomputable def c3382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0cfc3f2ff340f2333bf0df337c0d0034c0d3c343cd
noncomputable def c3382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3382tl c3382tr
noncomputable def c3382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3382t⟩
theorem c3382tl_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382tl.values = true := by
  decide +kernel
theorem c3382tr_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382tr.values = true := by
  decide +kernel
theorem c3382t_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3382tl c3382tr (by decide +kernel) c3382tl_closed c3382tr_closed
noncomputable def c3382 : VerifiedNonhalting4 := ⟨c3382M,
  GhostNGram.check_neverHalts c3382M c3382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3382t_closed)⟩
noncomputable def c3383M : Machine 4 := unpackMachine4 16670623457
noncomputable def c3383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df0c40f10034cfc00c0c3cf0f0031
noncomputable def c3383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff33833f3cfc3f203c8cf2f3c8cce
noncomputable def c3383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3383tl c3383tr
noncomputable def c3383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3383t⟩
theorem c3383tl_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tl.values = true := by
  decide +kernel
theorem c3383tr_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tr.values = true := by
  decide +kernel
theorem c3383t_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3383tl c3383tr (by decide +kernel) c3383tl_closed c3383tr_closed
noncomputable def c3383 : VerifiedNonhalting4 := ⟨c3383M,
  GhostNGram.check_neverHalts c3383M c3383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3383t_closed)⟩
noncomputable def c3384M : Machine 4 := unpackMachine4 20510623457
noncomputable def c3384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f1f0c7f3103c4cfc3ff0c3c00c00f03cf0031
noncomputable def c3384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3833f03c83f2333bf0df337c0d0034c0d3c37fcd
noncomputable def c3384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3384tl c3384tr
noncomputable def c3384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3384t⟩
theorem c3384tl_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384tl.values = true := by
  decide +kernel
theorem c3384tr_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384tr.values = true := by
  decide +kernel
theorem c3384t_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3384tl c3384tr (by decide +kernel) c3384tl_closed c3384tr_closed
noncomputable def c3384 : VerifiedNonhalting4 := ⟨c3384M,
  GhostNGram.check_neverHalts c3384M c3384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3384t_closed)⟩
noncomputable def c3385M : Machine 4 := unpackMachine4 21790623457
noncomputable def c3385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f133f0ffc00c0c3c3cf0031
noncomputable def c3385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0cfc0f20fc8ccefc37ccd3037c0d3c37fcd
noncomputable def c3385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3385tl c3385tr
noncomputable def c3385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3385t⟩
theorem c3385tl_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385tl.values = true := by
  decide +kernel
theorem c3385tr_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385tr.values = true := by
  decide +kernel
theorem c3385t_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3385tl c3385tr (by decide +kernel) c3385tl_closed c3385tr_closed
noncomputable def c3385 : VerifiedNonhalting4 := ⟨c3385M,
  GhostNGram.check_neverHalts c3385M c3385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3385t_closed)⟩
noncomputable def c3386M : Machine 4 := unpackMachine4 23070623457
noncomputable def c3386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f133f0ffc00c0c3c3cf0031
noncomputable def c3386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0cfc0f20fc8ccefc37ccd3037c0d3c37fcd
noncomputable def c3386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3386tl c3386tr
noncomputable def c3386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3386t⟩
theorem c3386tl_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386tl.values = true := by
  decide +kernel
theorem c3386tr_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386tr.values = true := by
  decide +kernel
theorem c3386t_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3386tl c3386tr (by decide +kernel) c3386tl_closed c3386tr_closed
noncomputable def c3386 : VerifiedNonhalting4 := ⟨c3386M,
  GhostNGram.check_neverHalts c3386M c3386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3386t_closed)⟩
noncomputable def c3387M : Machine 4 := unpackMachine4 3886623457
noncomputable def c3387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0034300d3ccc400f10003430fc000c4303c000c33030cc0f0f031
noncomputable def c3387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03cf30fcc3f83cfecf3fbc0f200fcbc0323c037c0cd003c830fe
noncomputable def c3387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c3387tl c3387tr
noncomputable def c3387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c3387t⟩
theorem c3387tl_closed : every (GhostNGram.checkLocal c3387M c3387S 2) c3387tl.values = true := by
  decide +kernel
theorem c3387tr_closed : every (GhostNGram.checkLocal c3387M c3387S 2) c3387tr.values = true := by
  decide +kernel
theorem c3387t_closed : every (GhostNGram.checkLocal c3387M c3387S 2) c3387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c3387tl c3387tr (by decide +kernel) c3387tl_closed c3387tr_closed
noncomputable def c3387 : VerifiedNonhalting4 := ⟨c3387M,
  GhostNGram.check_neverHalts c3387M c3387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3387t_closed)⟩
noncomputable def c3388M : Machine 4 := unpackMachine4 16686623457
noncomputable def c3388tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3800853d00018e6b074003cf1cd3501de000103400021582810001cd60a04000010ac1d6c6f89e27c1b1b80009a06c6e09e27c0003a158794000000006000038003794000fcd61e500000003281
noncomputable def c3388tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1da042a35c076e39a8d7000fcd55af8ed88008baa000e8555af8ed8cf1cbea0000ac14e08077e39aae100000194e08ed8cf13c5d01db89e3914ed88013c5d01de042ab840006b05382
noncomputable def c3388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31812193861) c3388tl c3388tr
noncomputable def c3388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9e398e6b9ac627804f085627898013021400200018000), (unpackWindows 4 3 5 0x3b6203b40038000), c3388t⟩
theorem c3388tl_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tl.values = true := by
  decide +kernel
theorem c3388tr_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tr.values = true := by
  decide +kernel
theorem c3388t_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31812193861) c3388tl c3388tr (by decide +kernel) c3388tl_closed c3388tr_closed
noncomputable def c3388 : VerifiedNonhalting4 := ⟨c3388M,
  GhostNGram.check_neverHalts c3388M c3388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3388t_closed)⟩
noncomputable def c3389M : Machine 4 := unpackMachine4 1342623457
noncomputable def c3389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f83cf03c8c0df0343f203c4031f0c40fc00c0c3c33f000d
noncomputable def c3389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3389t⟩
theorem c3389t_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389t.values = true := by
  decide +kernel
noncomputable def c3389 : VerifiedNonhalting4 := ⟨c3389M,
  GhostNGram.check_neverHalts c3389M c3389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3389t_closed)⟩
noncomputable def c3390M : Machine 4 := unpackMachine4 2622623457
noncomputable def c3390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100340f10cc7f31f3c4ffc00c4f3c00c0c3c33f3c31
noncomputable def c3390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83cf03c83f233fbccd0f37f0df034f0d0337fcd
noncomputable def c3390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3390tl c3390tr
noncomputable def c3390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3390t⟩
theorem c3390tl_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390tl.values = true := by
  decide +kernel
theorem c3390tr_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390tr.values = true := by
  decide +kernel
theorem c3390t_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3390tl c3390tr (by decide +kernel) c3390tl_closed c3390tr_closed
noncomputable def c3390 : VerifiedNonhalting4 := ⟨c3390M,
  GhostNGram.check_neverHalts c3390M c3390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3390t_closed)⟩
noncomputable def c3391M : Machine 4 := unpackMachine4 7742623457
noncomputable def c3391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c7ff1f0c7f3103c4cfc3ff0c3c00c03303cf0031
noncomputable def c3391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f3c0f20fc8cfefc37ccd3037c0d3c37fcd
noncomputable def c3391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3391tl c3391tr
noncomputable def c3391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3391t⟩
theorem c3391tl_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391tl.values = true := by
  decide +kernel
theorem c3391tr_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391tr.values = true := by
  decide +kernel
theorem c3391t_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3391tl c3391tr (by decide +kernel) c3391tl_closed c3391tr_closed
noncomputable def c3391 : VerifiedNonhalting4 := ⟨c3391M,
  GhostNGram.check_neverHalts c3391M c3391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3391t_closed)⟩
noncomputable def c3392M : Machine 4 := unpackMachine4 9022623457
noncomputable def c3392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c7ff10cc7f3103c4ffc00c4f3c00c0c3c33f3c31
noncomputable def c3392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f3c0f20fc8cfefc37ccd3037c0d3c37fcd
noncomputable def c3392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3392tl c3392tr
noncomputable def c3392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3392t⟩
theorem c3392tl_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392tl.values = true := by
  decide +kernel
theorem c3392tr_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392tr.values = true := by
  decide +kernel
theorem c3392t_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3392tl c3392tr (by decide +kernel) c3392tl_closed c3392tr_closed
noncomputable def c3392 : VerifiedNonhalting4 := ⟨c3392M,
  GhostNGram.check_neverHalts c3392M c3392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3392t_closed)⟩
noncomputable def c3393M : Machine 4 := unpackMachine4 10302623457
noncomputable def c3393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c7ff1fcc7c310cc40f13ff0f3c33f0ff000c0cf030f0031
noncomputable def c3393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f3c3f20cc80f233fbccd0f34f0d3037c0dfc37fcd
noncomputable def c3393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3393tl c3393tr
noncomputable def c3393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3393t⟩
theorem c3393tl_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tl.values = true := by
  decide +kernel
theorem c3393tr_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tr.values = true := by
  decide +kernel
theorem c3393t_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3393tl c3393tr (by decide +kernel) c3393tl_closed c3393tr_closed
noncomputable def c3393 : VerifiedNonhalting4 := ⟨c3393M,
  GhostNGram.check_neverHalts c3393M c3393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3393t_closed)⟩
noncomputable def c3394M : Machine 4 := unpackMachine4 14142623457
noncomputable def c3394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0ffc0f23037c0d0fcbc3103c4cfc00c0c3c00c400d
noncomputable def c3394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3394t⟩
theorem c3394t_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394t.values = true := by
  decide +kernel
noncomputable def c3394 : VerifiedNonhalting4 := ⟨c3394M,
  GhostNGram.check_neverHalts c3394M c3394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3394t_closed)⟩
noncomputable def c3395M : Machine 4 := unpackMachine4 15422623457
noncomputable def c3395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd3037cf1fcc40f1ffc4ffc00c4f3c00c0c3c33f3c31
noncomputable def c3395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83ff03c83f233fbccd3f37f0d0c34f0d3337fcd
noncomputable def c3395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3395tl c3395tr
noncomputable def c3395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3395t⟩
theorem c3395tl_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tl.values = true := by
  decide +kernel
theorem c3395tr_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tr.values = true := by
  decide +kernel
theorem c3395t_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3395tl c3395tr (by decide +kernel) c3395tl_closed c3395tr_closed
noncomputable def c3395 : VerifiedNonhalting4 := ⟨c3395M,
  GhostNGram.check_neverHalts c3395M c3395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3395t_closed)⟩
noncomputable def c3396M : Machine 4 := unpackMachine4 16702623457
noncomputable def c3396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0ffc0f23037c0d0fcbc3103c4cfc00c0c3c00c400d
noncomputable def c3396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3396t⟩
theorem c3396t_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396t.values = true := by
  decide +kernel
noncomputable def c3396 : VerifiedNonhalting4 := ⟨c3396M,
  GhostNGram.check_neverHalts c3396M c3396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3396t_closed)⟩
noncomputable def c3397M : Machine 4 := unpackMachine4 20542623457
noncomputable def c3397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f1f0c7f3103c4cfc3ff0c3c00c03f03cf0031
noncomputable def c3397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83ff03c83f233fbf0df337c0d0034c0d3c37fcd
noncomputable def c3397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3397tl c3397tr
noncomputable def c3397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3397t⟩
theorem c3397tl_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tl.values = true := by
  decide +kernel
theorem c3397tr_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tr.values = true := by
  decide +kernel
theorem c3397t_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3397tl c3397tr (by decide +kernel) c3397tl_closed c3397tr_closed
noncomputable def c3397 : VerifiedNonhalting4 := ⟨c3397M,
  GhostNGram.check_neverHalts c3397M c3397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3397t_closed)⟩
noncomputable def c3398M : Machine 4 := unpackMachine4 21822623457
noncomputable def c3398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7ff1fcc40f1f3c4ffc00c4f3c00c0c3c33f3c31
noncomputable def c3398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0ffc0f20fc8cfefc37ccd3037c0d3c37fcd
noncomputable def c3398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3398tl c3398tr
noncomputable def c3398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3398t⟩
theorem c3398tl_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tl.values = true := by
  decide +kernel
theorem c3398tr_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tr.values = true := by
  decide +kernel
theorem c3398t_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3398tl c3398tr (by decide +kernel) c3398tl_closed c3398tr_closed
noncomputable def c3398 : VerifiedNonhalting4 := ⟨c3398M,
  GhostNGram.check_neverHalts c3398M c3398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3398t_closed)⟩
noncomputable def c3399M : Machine 4 := unpackMachine4 23102623457
noncomputable def c3399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f133f0ffc00c0c3c3cf0031
noncomputable def c3399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0ffc0f20fc8cfefc37ccd3037c0d3c37fcd
noncomputable def c3399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3399tl c3399tr
noncomputable def c3399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3399t⟩
theorem c3399tl_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399tl.values = true := by
  decide +kernel
theorem c3399tr_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399tr.values = true := by
  decide +kernel
theorem c3399t_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3399tl c3399tr (by decide +kernel) c3399tl_closed c3399tr_closed
noncomputable def c3399 : VerifiedNonhalting4 := ⟨c3399M,
  GhostNGram.check_neverHalts c3399M c3399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3399t_closed)⟩
noncomputable def c3400M : Machine 4 := unpackMachine4 78631457
noncomputable def c3400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00fff2cfc8ff2303b0f1f037cfc00c0cfc03c43f2
noncomputable def c3400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3400t⟩
theorem c3400t_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400t.values = true := by
  decide +kernel
noncomputable def c3400 : VerifiedNonhalting4 := ⟨c3400M,
  GhostNGram.check_neverHalts c3400M c3400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3400t_closed)⟩
noncomputable def c3401M : Machine 4 := unpackMachine4 270631457
noncomputable def c3401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0033038ff2ffcbc0e0fcb0f1f037cfc00c0cfc03c73f2
noncomputable def c3401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3401t⟩
theorem c3401t_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401t.values = true := by
  decide +kernel
noncomputable def c3401 : VerifiedNonhalting4 := ⟨c3401M,
  GhostNGram.check_neverHalts c3401M c3401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3401t_closed)⟩
noncomputable def c3402M : Machine 4 := unpackMachine4 398631457
noncomputable def c3402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d0334ffc03c7c0d33c0ff000c0c303cc0cfc
noncomputable def c3402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c30fc8c0e0f37fcd0cc8f0e
noncomputable def c3402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3402tl c3402tr
noncomputable def c3402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3402t⟩
theorem c3402tl_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tl.values = true := by
  decide +kernel
theorem c3402tr_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tr.values = true := by
  decide +kernel
theorem c3402t_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3402tl c3402tr (by decide +kernel) c3402tl_closed c3402tr_closed
noncomputable def c3402 : VerifiedNonhalting4 := ⟨c3402M,
  GhostNGram.check_neverHalts c3402M c3402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3402t_closed)⟩
noncomputable def c3403M : Machine 4 := unpackMachine4 526631457
noncomputable def c3403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f37c0d3ff00f13334ff0ffc0cf000c3c30f3c0cfc
noncomputable def c3403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0c0c33c3b003c30c3f23038332ff34c323cc830e
noncomputable def c3403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3403tl c3403tr
noncomputable def c3403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3403t⟩
theorem c3403tl_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403tl.values = true := by
  decide +kernel
theorem c3403tr_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403tr.values = true := by
  decide +kernel
theorem c3403t_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3403tl c3403tr (by decide +kernel) c3403tl_closed c3403tr_closed
noncomputable def c3403 : VerifiedNonhalting4 := ⟨c3403M,
  GhostNGram.check_neverHalts c3403M c3403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3403t_closed)⟩
noncomputable def c3404M : Machine 4 := unpackMachine4 718631457
noncomputable def c3404t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cc03f30c038333200fc80f0e3033400f13c034f0f0000c330300c3f033cd
noncomputable def c3404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3404t⟩
theorem c3404t_closed : every (GhostNGram.checkLocal c3404M c3404S 2) c3404t.values = true := by
  decide +kernel
noncomputable def c3404 : VerifiedNonhalting4 := ⟨c3404M,
  GhostNGram.check_neverHalts c3404M c3404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3404t_closed)⟩
noncomputable def c3405M : Machine 4 := unpackMachine4 846631457
noncomputable def c3405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320fcbc0d3337ccdf3f00f100c3c3033f30f1
noncomputable def c3405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0efc3b033f03830e3fcbff2303b30e
noncomputable def c3405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3405tl c3405tr
noncomputable def c3405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3405t⟩
theorem c3405tl_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405tl.values = true := by
  decide +kernel
theorem c3405tr_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405tr.values = true := by
  decide +kernel
theorem c3405t_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3405tl c3405tr (by decide +kernel) c3405tl_closed c3405tr_closed
noncomputable def c3405 : VerifiedNonhalting4 := ⟨c3405M,
  GhostNGram.check_neverHalts c3405M c3405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3405t_closed)⟩
noncomputable def c3406M : Machine 4 := unpackMachine4 910631457
noncomputable def c3406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc333038ff2ffcbc0e0fcb0f1f037cfc00c0cfc03c73f2
noncomputable def c3406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3406t⟩
theorem c3406t_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406t.values = true := by
  decide +kernel
noncomputable def c3406 : VerifiedNonhalting4 := ⟨c3406M,
  GhostNGram.check_neverHalts c3406M c3406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3406t_closed)⟩
noncomputable def c3407M : Machine 4 := unpackMachine4 1038631457
noncomputable def c3407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f1f034cfc00c0cf03fc0ffc
noncomputable def c3407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf033c3ccc0eff343320fc8f0e
noncomputable def c3407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3407tl c3407tr
noncomputable def c3407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3407t⟩
theorem c3407tl_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tl.values = true := by
  decide +kernel
theorem c3407tr_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tr.values = true := by
  decide +kernel
theorem c3407t_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3407tl c3407tr (by decide +kernel) c3407tl_closed c3407tr_closed
noncomputable def c3407 : VerifiedNonhalting4 := ⟨c3407M,
  GhostNGram.check_neverHalts c3407M c3407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3407t_closed)⟩
noncomputable def c3408M : Machine 4 := unpackMachine4 1310631457
noncomputable def c3408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fc8c0e03c403033f3c0d
noncomputable def c3408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3408t⟩
theorem c3408t_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408t.values = true := by
  decide +kernel
noncomputable def c3408 : VerifiedNonhalting4 := ⟨c3408M,
  GhostNGram.check_neverHalts c3408M c3408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3408t_closed)⟩
noncomputable def c3409M : Machine 4 := unpackMachine4 2590631457
noncomputable def c3409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3cc0e03c83f2333bc3103c4cfc00c0c3c00c7c0d
noncomputable def c3409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3409t⟩
theorem c3409t_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409t.values = true := by
  decide +kernel
noncomputable def c3409 : VerifiedNonhalting4 := ⟨c3409M,
  GhostNGram.check_neverHalts c3409M c3409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3409t_closed)⟩
noncomputable def c3410M : Machine 4 := unpackMachine4 3870631457
noncomputable def c3410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34ffc03c7c0d33c0ff000c0c303cc0cfc
noncomputable def c3410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc8c0e3c38032f3343cdff34332
noncomputable def c3410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3410tl c3410tr
noncomputable def c3410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3410t⟩
theorem c3410tl_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410tl.values = true := by
  decide +kernel
theorem c3410tr_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410tr.values = true := by
  decide +kernel
theorem c3410t_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3410tl c3410tr (by decide +kernel) c3410tl_closed c3410tr_closed
noncomputable def c3410 : VerifiedNonhalting4 := ⟨c3410M,
  GhostNGram.check_neverHalts c3410M c3410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3410t_closed)⟩
noncomputable def c3411M : Machine 4 := unpackMachine4 7710631457
noncomputable def c3411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fc8c0e03c403033f3c0d
noncomputable def c3411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3411t⟩
theorem c3411t_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411t.values = true := by
  decide +kernel
noncomputable def c3411 : VerifiedNonhalting4 := ⟨c3411M,
  GhostNGram.check_neverHalts c3411M c3411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3411t_closed)⟩
noncomputable def c3412M : Machine 4 := unpackMachine4 8990631457
noncomputable def c3412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f133f0ffc00c0c3c3cf0031
noncomputable def c3412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cf0e3338fce03c83f2fc37ccdff34c0e
noncomputable def c3412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3412tl c3412tr
noncomputable def c3412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3412t⟩
theorem c3412tl_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tl.values = true := by
  decide +kernel
theorem c3412tr_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tr.values = true := by
  decide +kernel
theorem c3412t_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3412tl c3412tr (by decide +kernel) c3412tl_closed c3412tr_closed
noncomputable def c3412 : VerifiedNonhalting4 := ⟨c3412M,
  GhostNGram.check_neverHalts c3412M c3412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3412t_closed)⟩
noncomputable def c3413M : Machine 4 := unpackMachine4 10270631457
noncomputable def c3413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34ffc03c7c0d33c0ff000c0c303cc0cfc
noncomputable def c3413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc8c0e3c38032f3343cdff34332
noncomputable def c3413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3413tl c3413tr
noncomputable def c3413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3413t⟩
theorem c3413tl_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413tl.values = true := by
  decide +kernel
theorem c3413tr_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413tr.values = true := by
  decide +kernel
theorem c3413t_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3413tl c3413tr (by decide +kernel) c3413tl_closed c3413tr_closed
noncomputable def c3413 : VerifiedNonhalting4 := ⟨c3413M,
  GhostNGram.check_neverHalts c3413M c3413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3413t_closed)⟩
noncomputable def c3414M : Machine 4 := unpackMachine4 14110631457
noncomputable def c3414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d33f0ffc03c4cf000c0c303cc0ff0
noncomputable def c3414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fc8c0e3c3bfcd0337ccd0f34332
noncomputable def c3414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3414tl c3414tr
noncomputable def c3414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3414t⟩
theorem c3414tl_closed : every (GhostNGram.checkLocal c3414M c3414S 1) c3414tl.values = true := by
  decide +kernel
theorem c3414tr_closed : every (GhostNGram.checkLocal c3414M c3414S 1) c3414tr.values = true := by
  decide +kernel
theorem c3414t_closed : every (GhostNGram.checkLocal c3414M c3414S 1) c3414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3414tl c3414tr (by decide +kernel) c3414tl_closed c3414tr_closed
noncomputable def c3414 : VerifiedNonhalting4 := ⟨c3414M,
  GhostNGram.check_neverHalts c3414M c3414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3414t_closed)⟩
noncomputable def c3415M : Machine 4 := unpackMachine4 20510631457
noncomputable def c3415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3803f0fcbccdff34c0ef0340f10fc4cfc00c00f03ff3f0d
noncomputable def c3415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3415t⟩
theorem c3415t_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415t.values = true := by
  decide +kernel
noncomputable def c3415 : VerifiedNonhalting4 := ⟨c3415M,
  GhostNGram.check_neverHalts c3415M c3415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3415t_closed)⟩
noncomputable def c3416M : Machine 4 := unpackMachine4 21790631457
noncomputable def c3416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0fc8c0e03c403033f3c0d
noncomputable def c3416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3416t⟩
theorem c3416t_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416t.values = true := by
  decide +kernel
noncomputable def c3416 : VerifiedNonhalting4 := ⟨c3416M,
  GhostNGram.check_neverHalts c3416M c3416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3416t_closed)⟩
noncomputable def c3417M : Machine 4 := unpackMachine4 23070631457
noncomputable def c3417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f037f3103c7cf133f0ffc00c0c3c3cf3c31
noncomputable def c3417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccce3f3803f0fc8c0ef337fcd03c8f0e
noncomputable def c3417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3417tl c3417tr
noncomputable def c3417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3417t⟩
theorem c3417tl_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417tl.values = true := by
  decide +kernel
theorem c3417tr_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417tr.values = true := by
  decide +kernel
theorem c3417t_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3417tl c3417tr (by decide +kernel) c3417tl_closed c3417tr_closed
noncomputable def c3417 : VerifiedNonhalting4 := ⟨c3417M,
  GhostNGram.check_neverHalts c3417M c3417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3417t_closed)⟩
noncomputable def c3418M : Machine 4 := unpackMachine4 302631457
noncomputable def c3418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03000f00330f8ff2ffcbc3e0fcb0f1f037cfc00c0cfc03c73f2
noncomputable def c3418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3418t⟩
theorem c3418t_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418t.values = true := by
  decide +kernel
noncomputable def c3418 : VerifiedNonhalting4 := ⟨c3418M,
  GhostNGram.check_neverHalts c3418M c3418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3418t_closed)⟩
noncomputable def c3419M : Machine 4 := unpackMachine4 494631457
noncomputable def c3419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc340cdf03400d3034f0d3ff0ff033f0f3000c0c3033c00f1
noncomputable def c3419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30ffc33c0cc03f00ff0330f83f200f80320f37fcd0cc8f3e
noncomputable def c3419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3419tl c3419tr
noncomputable def c3419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3419t⟩
theorem c3419tl_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419tl.values = true := by
  decide +kernel
theorem c3419tr_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419tr.values = true := by
  decide +kernel
theorem c3419t_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3419tl c3419tr (by decide +kernel) c3419tl_closed c3419tr_closed
noncomputable def c3419 : VerifiedNonhalting4 := ⟨c3419M,
  GhostNGram.check_neverHalts c3419M c3419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3419t_closed)⟩
noncomputable def c3420M : Machine 4 := unpackMachine4 558631457
noncomputable def c3420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030fc8c3e03c403033f3c0d
noncomputable def c3420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3420t⟩
theorem c3420t_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420t.values = true := by
  decide +kernel
noncomputable def c3420 : VerifiedNonhalting4 := ⟨c3420M,
  GhostNGram.check_neverHalts c3420M c3420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3420t_closed)⟩
noncomputable def c3421M : Machine 4 := unpackMachine4 878631457
noncomputable def c3421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c3033f3c0d
noncomputable def c3421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c3421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3421tl c3421tr
noncomputable def c3421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3421t⟩
theorem c3421tl_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421tl.values = true := by
  decide +kernel
theorem c3421tr_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421tr.values = true := by
  decide +kernel
theorem c3421t_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3421tl c3421tr (by decide +kernel) c3421tl_closed c3421tr_closed
noncomputable def c3421 : VerifiedNonhalting4 := ⟨c3421M,
  GhostNGram.check_neverHalts c3421M c3421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3421t_closed)⟩
noncomputable def c3422M : Machine 4 := unpackMachine4 942631457
noncomputable def c3422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3ef0fbc0d00c0cfc03c43f2
noncomputable def c3422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3422t⟩
theorem c3422t_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422t.values = true := by
  decide +kernel
noncomputable def c3422 : VerifiedNonhalting4 := ⟨c3422M,
  GhostNGram.check_neverHalts c3422M c3422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3422t_closed)⟩
noncomputable def c3423M : Machine 4 := unpackMachine4 1070631457
noncomputable def c3423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330fc8c3e03c403033f3c0d
noncomputable def c3423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3423t⟩
theorem c3423t_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423t.values = true := by
  decide +kernel
noncomputable def c3423 : VerifiedNonhalting4 := ⟨c3423M,
  GhostNGram.check_neverHalts c3423M c3423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3423t_closed)⟩
noncomputable def c3424M : Machine 4 := unpackMachine4 1134631457
noncomputable def c3424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f37c0d3337ccd33f0ffc00c0cf03fc00f1
noncomputable def c3424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff30cf8f3e0cc83f230fbc33
noncomputable def c3424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3424tl c3424tr
noncomputable def c3424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3424t⟩
theorem c3424tl_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tl.values = true := by
  decide +kernel
theorem c3424tr_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tr.values = true := by
  decide +kernel
theorem c3424t_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3424tl c3424tr (by decide +kernel) c3424tl_closed c3424tr_closed
noncomputable def c3424 : VerifiedNonhalting4 := ⟨c3424M,
  GhostNGram.check_neverHalts c3424M c3424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3424t_closed)⟩
noncomputable def c3425M : Machine 4 := unpackMachine4 2622631457
noncomputable def c3425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c34ffc03c400d33c0ff000c0c303cc0cfc
noncomputable def c3425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f230f8f3eff340320337ccd0f34332
noncomputable def c3425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3425tl c3425tr
noncomputable def c3425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3425t⟩
theorem c3425tl_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tl.values = true := by
  decide +kernel
theorem c3425tr_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tr.values = true := by
  decide +kernel
theorem c3425t_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3425tl c3425tr (by decide +kernel) c3425tl_closed c3425tr_closed
noncomputable def c3425 : VerifiedNonhalting4 := ⟨c3425M,
  GhostNGram.check_neverHalts c3425M c3425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3425t_closed)⟩
noncomputable def c3426M : Machine 4 := unpackMachine4 7742631457
noncomputable def c3426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffc343f230f80f100c033033f3c0d
noncomputable def c3426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3426t⟩
theorem c3426t_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426t.values = true := by
  decide +kernel
noncomputable def c3426 : VerifiedNonhalting4 := ⟨c3426M,
  GhostNGram.check_neverHalts c3426M c3426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3426t_closed)⟩
noncomputable def c3427M : Machine 4 := unpackMachine4 9022631457
noncomputable def c3427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc4331fcc40f133f0ffc00c0c3c3cf3c31
noncomputable def c3427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cf3e33f8ffe03c83f2fc37ccdff34c3e
noncomputable def c3427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3427tl c3427tr
noncomputable def c3427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3427t⟩
theorem c3427tl_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427tl.values = true := by
  decide +kernel
theorem c3427tr_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427tr.values = true := by
  decide +kernel
theorem c3427t_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3427tl c3427tr (by decide +kernel) c3427tl_closed c3427tr_closed
noncomputable def c3427 : VerifiedNonhalting4 := ⟨c3427M,
  GhostNGram.check_neverHalts c3427M c3427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3427t_closed)⟩
noncomputable def c3428M : Machine 4 := unpackMachine4 10302631457
noncomputable def c3428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3e3cf83320f37fcd0fcbf0d03c7c0d33f003033c0ff03ff3ccd
noncomputable def c3428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3428t⟩
theorem c3428t_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428t.values = true := by
  decide +kernel
noncomputable def c3428 : VerifiedNonhalting4 := ⟨c3428M,
  GhostNGram.check_neverHalts c3428M c3428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3428t_closed)⟩
noncomputable def c3429M : Machine 4 := unpackMachine4 14142631457
noncomputable def c3429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3f230f8cfef0c40f100c0c3c33f3c0d
noncomputable def c3429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3429t⟩
theorem c3429t_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429t.values = true := by
  decide +kernel
noncomputable def c3429 : VerifiedNonhalting4 := ⟨c3429M,
  GhostNGram.check_neverHalts c3429M c3429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3429t_closed)⟩
noncomputable def c3430M : Machine 4 := unpackMachine4 16702631457
noncomputable def c3430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fc8c3e03c403033f3c0d
noncomputable def c3430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3430t⟩
theorem c3430t_closed : every (GhostNGram.checkLocal c3430M c3430S 1) c3430t.values = true := by
  decide +kernel
noncomputable def c3430 : VerifiedNonhalting4 := ⟨c3430M,
  GhostNGram.check_neverHalts c3430M c3430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3430t_closed)⟩
noncomputable def c3431M : Machine 4 := unpackMachine4 20542631457
noncomputable def c3431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80ff0fcbccdff34c3ef0340f10fc4cfc00c03f03ff3f0d
noncomputable def c3431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3431t⟩
theorem c3431t_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431t.values = true := by
  decide +kernel
noncomputable def c3431 : VerifiedNonhalting4 := ⟨c3431M,
  GhostNGram.check_neverHalts c3431M c3431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3431t_closed)⟩
noncomputable def c3432M : Machine 4 := unpackMachine4 21822631457
noncomputable def c3432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03fc3f2f337fcd30f83f1f034ffc00c0cfc03c7f0d
noncomputable def c3432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3432t⟩
theorem c3432t_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432t.values = true := by
  decide +kernel
noncomputable def c3432 : VerifiedNonhalting4 := ⟨c3432M,
  GhostNGram.check_neverHalts c3432M c3432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3432t_closed)⟩
noncomputable def c3433M : Machine 4 := unpackMachine4 23102631457
noncomputable def c3433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fc8c3e03c403033f3c0d
noncomputable def c3433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3433t⟩
theorem c3433t_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433t.values = true := by
  decide +kernel
noncomputable def c3433 : VerifiedNonhalting4 := ⟨c3433M,
  GhostNGram.check_neverHalts c3433M c3433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3433t_closed)⟩
noncomputable def c3434M : Machine 4 := unpackMachine4 1301039457
noncomputable def c3434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cfc0cfc3ff333000c30300cc30f0
noncomputable def c3434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0fc83ce303fccd3fc7c0dfc37fcd
noncomputable def c3434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3434tl c3434tr
noncomputable def c3434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3434t⟩
theorem c3434tl_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tl.values = true := by
  decide +kernel
theorem c3434tr_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tr.values = true := by
  decide +kernel
theorem c3434t_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3434tl c3434tr (by decide +kernel) c3434tl_closed c3434tr_closed
noncomputable def c3434 : VerifiedNonhalting4 := ⟨c3434M,
  GhostNGram.check_neverHalts c3434M c3434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3434t_closed)⟩
noncomputable def c3435M : Machine 4 := unpackMachine4 1323439457
noncomputable def c3435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf034ff1ffc7cf103c4cf10fc4cfc0fc33f003c0030c0c3c30c3c0ffc
noncomputable def c3435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303cffefffbc0ff3fbc3e33fbc32f337fcd0fc83fe
noncomputable def c3435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3435tl c3435tr
noncomputable def c3435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3435t⟩
theorem c3435tl_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435tl.values = true := by
  decide +kernel
theorem c3435tr_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435tr.values = true := by
  decide +kernel
theorem c3435t_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3435tl c3435tr (by decide +kernel) c3435tl_closed c3435tr_closed
noncomputable def c3435 : VerifiedNonhalting4 := ⟨c3435M,
  GhostNGram.check_neverHalts c3435M c3435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3435t_closed)⟩
noncomputable def c3436M : Machine 4 := unpackMachine4 1333039457
noncomputable def c3436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf133f0ffc03c43f000c3030c3c33f0
noncomputable def c3436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3fe303ffcd3fc7c0df3343f2
noncomputable def c3436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3436tl c3436tr
noncomputable def c3436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3436t⟩
theorem c3436tl_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436tl.values = true := by
  decide +kernel
theorem c3436tr_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436tr.values = true := by
  decide +kernel
theorem c3436t_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3436tl c3436tr (by decide +kernel) c3436tl_closed c3436tr_closed
noncomputable def c3436 : VerifiedNonhalting4 := ⟨c3436M,
  GhostNGram.check_neverHalts c3436M c3436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3436t_closed)⟩
noncomputable def c3437M : Machine 4 := unpackMachine4 1336239457
noncomputable def c3437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4ffc03c73f000c3030c3c0cfc
noncomputable def c3437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3fe303ffcd3fc7c0df3343f2
noncomputable def c3437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3437tl c3437tr
noncomputable def c3437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3437t⟩
theorem c3437tl_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437tl.values = true := by
  decide +kernel
theorem c3437tr_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437tr.values = true := by
  decide +kernel
theorem c3437t_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3437tl c3437tr (by decide +kernel) c3437tl_closed c3437tr_closed
noncomputable def c3437 : VerifiedNonhalting4 := ⟨c3437M,
  GhostNGram.check_neverHalts c3437M c3437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3437t_closed)⟩
noncomputable def c3438M : Machine 4 := unpackMachine4 2574639457
noncomputable def c3438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0340f2f0c40f1c3c7cfc00c7c3c00c0c3c33f3031
noncomputable def c3438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cccef33b00fcfc8ff233cbcf20fcbff2
noncomputable def c3438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3438tl c3438tr
noncomputable def c3438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3438t⟩
theorem c3438tl_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438tl.values = true := by
  decide +kernel
theorem c3438tr_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438tr.values = true := by
  decide +kernel
theorem c3438t_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3438tl c3438tr (by decide +kernel) c3438tl_closed c3438tr_closed
noncomputable def c3438 : VerifiedNonhalting4 := ⟨c3438M,
  GhostNGram.check_neverHalts c3438M c3438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3438t_closed)⟩
noncomputable def c3439M : Machine 4 := unpackMachine4 2581039457
noncomputable def c3439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcfcf0cfcf3f033c00c0330f0f0f3c
noncomputable def c3439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f1c3c4cf1f3c7f31c0c7c31ccc40f1
noncomputable def c3439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3439tll c3439tlr
noncomputable def c3439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff233cbcf20fcbccdffc7c0dfc37fcd
noncomputable def c3439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3cfce333bcce0f3bfce
noncomputable def c3439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3439trl c3439trr
noncomputable def c3439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3439tl c3439tr
noncomputable def c3439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3439t⟩
theorem c3439tll_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439tll.values = true := by
  decide +kernel
theorem c3439tlr_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439tlr.values = true := by
  decide +kernel
theorem c3439tl_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3439tll c3439tlr (by decide +kernel) c3439tll_closed c3439tlr_closed
theorem c3439trl_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439trl.values = true := by
  decide +kernel
theorem c3439trr_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439trr.values = true := by
  decide +kernel
theorem c3439tr_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3439trl c3439trr (by decide +kernel) c3439trl_closed c3439trr_closed
theorem c3439t_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3439tl c3439tr (by decide +kernel) c3439tl_closed c3439tr_closed
noncomputable def c3439 : VerifiedNonhalting4 := ⟨c3439M,
  GhostNGram.check_neverHalts c3439M c3439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3439t_closed)⟩
noncomputable def c3440M : Machine 4 := unpackMachine4 2590639457
noncomputable def c3440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f1c3c7c0df3f303100c3c3c33f3c31
noncomputable def c3440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f333bcce0fc8ff2ffc8c0f
noncomputable def c3440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3440tl c3440tr
noncomputable def c3440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3440t⟩
theorem c3440tl_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440tl.values = true := by
  decide +kernel
theorem c3440tr_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440tr.values = true := by
  decide +kernel
theorem c3440t_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3440tl c3440tr (by decide +kernel) c3440tl_closed c3440tr_closed
noncomputable def c3440 : VerifiedNonhalting4 := ⟨c3440M,
  GhostNGram.check_neverHalts c3440M c3440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3440t_closed)⟩
noncomputable def c3441M : Machine 4 := unpackMachine4 2603439457
noncomputable def c3441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdf0cbc0d03c70f13337cfcc0c7c3c00c3c3033f3c31
noncomputable def c3441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3fc3e33f8ff2f3c83f2ffcbcfe
noncomputable def c3441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3441tl c3441tr
noncomputable def c3441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3441t⟩
theorem c3441tl_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441tl.values = true := by
  decide +kernel
theorem c3441tr_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441tr.values = true := by
  decide +kernel
theorem c3441t_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3441tl c3441tr (by decide +kernel) c3441tl_closed c3441tr_closed
noncomputable def c3441 : VerifiedNonhalting4 := ⟨c3441M,
  GhostNGram.check_neverHalts c3441M c3441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3441t_closed)⟩
noncomputable def c3442M : Machine 4 := unpackMachine4 2606639457
noncomputable def c3442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f33fbcf20fcbcfef037c3103c4cfc00c3c3cc0c4cf2
noncomputable def c3442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3442t⟩
theorem c3442t_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442t.values = true := by
  decide +kernel
noncomputable def c3442 : VerifiedNonhalting4 := ⟨c3442M,
  GhostNGram.check_neverHalts c3442M c3442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3442t_closed)⟩
noncomputable def c3443M : Machine 4 := unpackMachine4 2613039457
noncomputable def c3443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d33340f1c0c7c31c3c43fc3ff0cfc00c3c3cf3f3ffc
noncomputable def c3443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3fff233f83f233cbcf23fcbcfe
noncomputable def c3443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3443tl c3443tr
noncomputable def c3443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3443t⟩
theorem c3443tl_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443tl.values = true := by
  decide +kernel
theorem c3443tr_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443tr.values = true := by
  decide +kernel
theorem c3443t_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3443tl c3443tr (by decide +kernel) c3443tl_closed c3443tr_closed
noncomputable def c3443 : VerifiedNonhalting4 := ⟨c3443M,
  GhostNGram.check_neverHalts c3443M c3443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3443t_closed)⟩
noncomputable def c3444M : Machine 4 := unpackMachine4 2616239457
noncomputable def c3444tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c7f0313cff3f3fc300c4f0fcfc3f3f03c000c0f03c0c3f033fc
noncomputable def c3444tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd3cf37f00d3c337f0cd30fc7c3f1303c7c0f100fc4f00d
noncomputable def c3444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3444tll c3444tlr
noncomputable def c3444trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff2fffcbf3f203fc83ff200fc833f20c3c8f0f2fc3c8f3f2
noncomputable def c3444trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0fffc3ff30f03c3c3f0ffc03c330ffc3f8300f3c03cf30f
noncomputable def c3444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c3444trl c3444trr
noncomputable def c3444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c3444tl c3444tr
noncomputable def c3444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3444t⟩
theorem c3444tll_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tll.values = true := by
  decide +kernel
theorem c3444tlr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tlr.values = true := by
  decide +kernel
theorem c3444tl_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3444tll c3444tlr (by decide +kernel) c3444tll_closed c3444tlr_closed
theorem c3444trl_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trl.values = true := by
  decide +kernel
theorem c3444trr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trr.values = true := by
  decide +kernel
theorem c3444tr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c3444trl c3444trr (by decide +kernel) c3444trl_closed c3444trr_closed
theorem c3444t_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c3444tl c3444tr (by decide +kernel) c3444tl_closed c3444tr_closed
noncomputable def c3444 : VerifiedNonhalting4 := ⟨c3444M,
  GhostNGram.check_neverHalts c3444M c3444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3444t_closed)⟩
noncomputable def c3445M : Machine 4 := unpackMachine4 3969839457
noncomputable def c3445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc0d03370cdf3f00f100c0c3033f30f1
noncomputable def c3445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3c0ff03303c303cfc8ff2ffcb303
noncomputable def c3445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3445tl c3445tr
noncomputable def c3445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3445t⟩
theorem c3445tl_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445tl.values = true := by
  decide +kernel
theorem c3445tr_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445tr.values = true := by
  decide +kernel
theorem c3445t_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3445tl c3445tr (by decide +kernel) c3445tl_closed c3445tr_closed
noncomputable def c3445 : VerifiedNonhalting4 := ⟨c3445M,
  GhostNGram.check_neverHalts c3445M c3445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3445t_closed)⟩
noncomputable def c3446M : Machine 4 := unpackMachine4 4097839457
noncomputable def c3446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f203370cd00c80f1c3c4cfc00c0c30f3f3c0d
noncomputable def c3446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0c3c30c00fcc0cf033fcbff20c0ff03
noncomputable def c3446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3446tl c3446tr
noncomputable def c3446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3446t⟩
theorem c3446tl_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446tl.values = true := by
  decide +kernel
theorem c3446tr_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446tr.values = true := by
  decide +kernel
theorem c3446t_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3446tl c3446tr (by decide +kernel) c3446tl_closed c3446tr_closed
noncomputable def c3446 : VerifiedNonhalting4 := ⟨c3446M,
  GhostNGram.check_neverHalts c3446M c3446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3446t_closed)⟩
noncomputable def c3447M : Machine 4 := unpackMachine4 4417839457
noncomputable def c3447tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc330f00f3c33cf0cccc33f30000c33030cf0c030f0
noncomputable def c3447tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0d3c034fc0d3cc343cfc0ffc33ff00c3f000f1
noncomputable def c3447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c3447tll c3447tlr
noncomputable def c3447trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc8cc3200cc8c33203f34cfcd3333403cd30f34c032
noncomputable def c3447trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f0fc0c300f0303c330300fc800030300c0f03
noncomputable def c3447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c3447trl c3447trr
noncomputable def c3447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c3447tl c3447tr
noncomputable def c3447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3447t⟩
theorem c3447tll_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447tll.values = true := by
  decide +kernel
theorem c3447tlr_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447tlr.values = true := by
  decide +kernel
theorem c3447tl_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c3447tll c3447tlr (by decide +kernel) c3447tll_closed c3447tlr_closed
theorem c3447trl_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447trl.values = true := by
  decide +kernel
theorem c3447trr_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447trr.values = true := by
  decide +kernel
theorem c3447tr_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c3447trl c3447trr (by decide +kernel) c3447trl_closed c3447trr_closed
theorem c3447t_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c3447tl c3447tr (by decide +kernel) c3447tl_closed c3447tr_closed
noncomputable def c3447 : VerifiedNonhalting4 := ⟨c3447M,
  GhostNGram.check_neverHalts c3447M c3447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3447t_closed)⟩
noncomputable def c3448M : Machine 4 := unpackMachine4 4545839457
noncomputable def c3448t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f03c3c03f20cf34c0320cccc00f13c034f0f0000c330300c3f0c0cd
noncomputable def c3448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3448t⟩
theorem c3448t_closed : every (GhostNGram.checkLocal c3448M c3448S 2) c3448t.values = true := by
  decide +kernel
noncomputable def c3448 : VerifiedNonhalting4 := ⟨c3448M,
  GhostNGram.check_neverHalts c3448M c3448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3448t_closed)⟩
noncomputable def c3449M : Machine 4 := unpackMachine4 4737839457
noncomputable def c3449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320fcbc0d03370cdf3f00f100c0c3033f30f1
noncomputable def c3449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0fccccf333fcbff20ccff33
noncomputable def c3449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3449tl c3449tr
noncomputable def c3449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3449t⟩
theorem c3449tl_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449tl.values = true := by
  decide +kernel
theorem c3449tr_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449tr.values = true := by
  decide +kernel
theorem c3449t_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3449tl c3449tr (by decide +kernel) c3449tl_closed c3449tr_closed
noncomputable def c3449 : VerifiedNonhalting4 := ⟨c3449M,
  GhostNGram.check_neverHalts c3449M c3449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3449t_closed)⟩
noncomputable def c3450M : Machine 4 := unpackMachine4 4929839457
noncomputable def c3450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30d3fc340cf10f3f000f13c03733f0cffc330f0000c33030cf3c030fc
noncomputable def c3450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0f00ccc33330fcccc33233cc8cfcd03334c3cd300c803f2
noncomputable def c3450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c3450tl c3450tr
noncomputable def c3450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3450t⟩
theorem c3450tl_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450tl.values = true := by
  decide +kernel
theorem c3450tr_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450tr.values = true := by
  decide +kernel
theorem c3450t_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c3450tl c3450tr (by decide +kernel) c3450tl_closed c3450tr_closed
noncomputable def c3450 : VerifiedNonhalting4 := ⟨c3450M,
  GhostNGram.check_neverHalts c3450M c3450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3450t_closed)⟩
noncomputable def c3451M : Machine 4 := unpackMachine4 5185839457
noncomputable def c3451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fff2cfc8ff2c00f0f1f037cfc00c0cfc03c43f2
noncomputable def c3451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3451t⟩
theorem c3451t_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451t.values = true := by
  decide +kernel
noncomputable def c3451 : VerifiedNonhalting4 := ⟨c3451M,
  GhostNGram.check_neverHalts c3451M c3451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3451t_closed)⟩
noncomputable def c3452M : Machine 4 := unpackMachine4 5377839457
noncomputable def c3452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000cff2ffcb0030fcb0f1f037cfc00c0cfc03c73f2
noncomputable def c3452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3452t⟩
theorem c3452t_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452t.values = true := by
  decide +kernel
noncomputable def c3452 : VerifiedNonhalting4 := ⟨c3452M,
  GhostNGram.check_neverHalts c3452M c3452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3452t_closed)⟩
noncomputable def c3453M : Machine 4 := unpackMachine4 5505839457
noncomputable def c3453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cc0f0fcb0030c0fc0dfc34cfc00c0c3003c40cd
noncomputable def c3453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3453t⟩
theorem c3453t_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453t.values = true := by
  decide +kernel
noncomputable def c3453 : VerifiedNonhalting4 := ⟨c3453M,
  GhostNGram.check_neverHalts c3453M c3453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3453t_closed)⟩
noncomputable def c3454M : Machine 4 := unpackMachine4 5633839457
noncomputable def c3454tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c3454tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3337c0d33f0ffc03c7f0d
noncomputable def c3454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c3454tll c3454tlr
noncomputable def c3454trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cf320fc8c323f37fcd00c8332
noncomputable def c3454trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cc0f0c3c3c3cc0c0c3c30f3c3
noncomputable def c3454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c3454trl c3454trr
noncomputable def c3454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3454tl c3454tr
noncomputable def c3454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3454t⟩
theorem c3454tll_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454tll.values = true := by
  decide +kernel
theorem c3454tlr_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454tlr.values = true := by
  decide +kernel
theorem c3454tl_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c3454tll c3454tlr (by decide +kernel) c3454tll_closed c3454tlr_closed
theorem c3454trl_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454trl.values = true := by
  decide +kernel
theorem c3454trr_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454trr.values = true := by
  decide +kernel
theorem c3454tr_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c3454trl c3454trr (by decide +kernel) c3454trl_closed c3454trr_closed
theorem c3454t_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3454tl c3454tr (by decide +kernel) c3454tl_closed c3454tr_closed
noncomputable def c3454 : VerifiedNonhalting4 := ⟨c3454M,
  GhostNGram.check_neverHalts c3454M c3454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3454t_closed)⟩
noncomputable def c3455M : Machine 4 := unpackMachine4 5697839457
noncomputable def c3455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f003300c00ff0343f200c0cfc03c4003
noncomputable def c3455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3455t⟩
theorem c3455t_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455t.values = true := by
  decide +kernel
noncomputable def c3455 : VerifiedNonhalting4 := ⟨c3455M,
  GhostNGram.check_neverHalts c3455M c3455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3455t_closed)⟩
noncomputable def c3456M : Machine 4 := unpackMachine4 5825839457
noncomputable def c3456t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c0f0f0cccc03f2300cc03f33033400f13c034f0f0000c330300c3f033cd
noncomputable def c3456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3456t⟩
theorem c3456t_closed : every (GhostNGram.checkLocal c3456M c3456S 2) c3456t.values = true := by
  decide +kernel
noncomputable def c3456 : VerifiedNonhalting4 := ⟨c3456M,
  GhostNGram.check_neverHalts c3456M c3456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3456t_closed)⟩
noncomputable def c3457M : Machine 4 := unpackMachine4 6017839457
noncomputable def c3457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0fc0ccff2ffc8c330fcb0f1f037cfc00c0cfc03c73f2
noncomputable def c3457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3457t⟩
theorem c3457t_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457t.values = true := by
  decide +kernel
noncomputable def c3457 : VerifiedNonhalting4 := ⟨c3457M,
  GhostNGram.check_neverHalts c3457M c3457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3457t_closed)⟩
noncomputable def c3458M : Machine 4 := unpackMachine4 6145839457
noncomputable def c3458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc340f10fc7c0d3fc0cfc00c00f033c0ffc
noncomputable def c3458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3f0f3cfccc0fc0cc3330f37fcd0fcb333
noncomputable def c3458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3458tl c3458tr
noncomputable def c3458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3458t⟩
theorem c3458tl_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458tl.values = true := by
  decide +kernel
theorem c3458tr_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458tr.values = true := by
  decide +kernel
theorem c3458t_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3458tl c3458tr (by decide +kernel) c3458tl_closed c3458tr_closed
noncomputable def c3458 : VerifiedNonhalting4 := ⟨c3458M,
  GhostNGram.check_neverHalts c3458M c3458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3458t_closed)⟩
noncomputable def c3459M : Machine 4 := unpackMachine4 6337839457
noncomputable def c3459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cffcd0fc803303c7c0d00c0cfc3ff3ccd
noncomputable def c3459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3c0cfcfccff3c3cccf30fcc00f
noncomputable def c3459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3459tl c3459tr
noncomputable def c3459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3459t⟩
theorem c3459tl_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459tl.values = true := by
  decide +kernel
theorem c3459tr_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459tr.values = true := by
  decide +kernel
theorem c3459t_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3459tl c3459tr (by decide +kernel) c3459tl_closed c3459tr_closed
noncomputable def c3459 : VerifiedNonhalting4 := ⟨c3459M,
  GhostNGram.check_neverHalts c3459M c3459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3459t_closed)⟩
noncomputable def c3460M : Machine 4 := unpackMachine4 7685039457
noncomputable def c3460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0343f20338c3100c003c33f00f1
noncomputable def c3460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3460t⟩
theorem c3460t_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460t.values = true := by
  decide +kernel
noncomputable def c3460 : VerifiedNonhalting4 := ⟨c3460M,
  GhostNGram.check_neverHalts c3460M c3460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3460t_closed)⟩
noncomputable def c3461M : Machine 4 := unpackMachine4 7694639457
noncomputable def c3461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3f2033800f30c40f100c003c33f3c0d
noncomputable def c3461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3461t⟩
theorem c3461t_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461t.values = true := by
  decide +kernel
noncomputable def c3461 : VerifiedNonhalting4 := ⟨c3461M,
  GhostNGram.check_neverHalts c3461M c3461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3461t_closed)⟩
noncomputable def c3462M : Machine 4 := unpackMachine4 7701039457
noncomputable def c3462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c0ff037f0d0fc8c313cc403c00c033033f00f1
noncomputable def c3462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3462t⟩
theorem c3462t_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462t.values = true := by
  decide +kernel
noncomputable def c3462 : VerifiedNonhalting4 := ⟨c3462M,
  GhostNGram.check_neverHalts c3462M c3462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3462t_closed)⟩
noncomputable def c3463M : Machine 4 := unpackMachine4 7717039457
noncomputable def c3463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff3f8c0f03fbc0d0fc8cfef0c4cfc30c4c3c00c003cf0f00f1
noncomputable def c3463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3463t⟩
theorem c3463t_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463t.values = true := by
  decide +kernel
noncomputable def c3463 : VerifiedNonhalting4 := ⟨c3463M,
  GhostNGram.check_neverHalts c3463M c3463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3463t_closed)⟩
noncomputable def c3464M : Machine 4 := unpackMachine4 7720239457
noncomputable def c3464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc0d0fc80fe30c40f100c003c33f0c0d
noncomputable def c3464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3464t⟩
theorem c3464t_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464t.values = true := by
  decide +kernel
noncomputable def c3464 : VerifiedNonhalting4 := ⟨c3464M,
  GhostNGram.check_neverHalts c3464M c3464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3464t_closed)⟩
noncomputable def c3465M : Machine 4 := unpackMachine4 7723439457
noncomputable def c3465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f0c3cf0f3f3cf3c3ff000c3c30fcc003c
noncomputable def c3465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37cf1ffc7c0d3cc7f31fff0c31f0c40f1
noncomputable def c3465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3465tll c3465tlr
noncomputable def c3465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e3cf83f2ffc8c3ef0cbf32f334fcdff37cf2
noncomputable def c3465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f3ffbffe03f8cfef3f8c0f
noncomputable def c3465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3465trl c3465trr
noncomputable def c3465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3465tl c3465tr
noncomputable def c3465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3465t⟩
theorem c3465tll_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465tll.values = true := by
  decide +kernel
theorem c3465tlr_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465tlr.values = true := by
  decide +kernel
theorem c3465tl_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3465tll c3465tlr (by decide +kernel) c3465tll_closed c3465tlr_closed
theorem c3465trl_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465trl.values = true := by
  decide +kernel
theorem c3465trr_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465trr.values = true := by
  decide +kernel
theorem c3465tr_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3465trl c3465trr (by decide +kernel) c3465trl_closed c3465trr_closed
theorem c3465t_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3465tl c3465tr (by decide +kernel) c3465tl_closed c3465tr_closed
noncomputable def c3465 : VerifiedNonhalting4 := ⟨c3465M,
  GhostNGram.check_neverHalts c3465M c3465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3465t_closed)⟩
noncomputable def c3466M : Machine 4 := unpackMachine4 7726639457
noncomputable def c3466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0343f203f8c3100c003c33f00f1
noncomputable def c3466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3466t⟩
theorem c3466t_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466t.values = true := by
  decide +kernel
noncomputable def c3466 : VerifiedNonhalting4 := ⟨c3466M,
  GhostNGram.check_neverHalts c3466M c3466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3466t_closed)⟩
noncomputable def c3467M : Machine 4 := unpackMachine4 7733039457
noncomputable def c3467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c313cc4cfc00c03f000f0ffc
noncomputable def c3467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0fe303ffcdf037f0df3343f2
noncomputable def c3467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3467tl c3467tr
noncomputable def c3467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3467t⟩
theorem c3467tl_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tl.values = true := by
  decide +kernel
theorem c3467tr_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tr.values = true := by
  decide +kernel
theorem c3467t_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3467tl c3467tr (by decide +kernel) c3467tl_closed c3467tr_closed
noncomputable def c3467 : VerifiedNonhalting4 := ⟨c3467M,
  GhostNGram.check_neverHalts c3467M c3467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3467t_closed)⟩
noncomputable def c3468M : Machine 4 := unpackMachine4 7736239457
noncomputable def c3468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0fe303ffcdfc37ccd0fc83f13cc40f13ff003000f0cfc30c7c0d
noncomputable def c3468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3468t⟩
theorem c3468t_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468t.values = true := by
  decide +kernel
noncomputable def c3468 : VerifiedNonhalting4 := ⟨c3468M,
  GhostNGram.check_neverHalts c3468M c3468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3468t_closed)⟩
noncomputable def c3469M : Machine 4 := unpackMachine4 7739439457
noncomputable def c3469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0343f203f8c3100c003c33f00f1
noncomputable def c3469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3469t⟩
theorem c3469t_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469t.values = true := by
  decide +kernel
noncomputable def c3469 : VerifiedNonhalting4 := ⟨c3469M,
  GhostNGram.check_neverHalts c3469M c3469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3469t_closed)⟩
noncomputable def c3470M : Machine 4 := unpackMachine4 9025839457
noncomputable def c3470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3f2000c00d00c0cfc03c7c0d
noncomputable def c3470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3470t⟩
theorem c3470t_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470t.values = true := by
  decide +kernel
noncomputable def c3470 : VerifiedNonhalting4 := ⟨c3470M,
  GhostNGram.check_neverHalts c3470M c3470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3470t_closed)⟩
noncomputable def c3471M : Machine 4 := unpackMachine4 9217839457
noncomputable def c3471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3f2000c00d00c0cfc03c7c0d
noncomputable def c3471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3471t⟩
theorem c3471t_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471t.values = true := by
  decide +kernel
noncomputable def c3471 : VerifiedNonhalting4 := ⟨c3471M,
  GhostNGram.check_neverHalts c3471M c3471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3471t_closed)⟩
noncomputable def c3472M : Machine 4 := unpackMachine4 9345839457
noncomputable def c3472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3f2000c00d00c0cfc03c7c0d
noncomputable def c3472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3472t⟩
theorem c3472t_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472t.values = true := by
  decide +kernel
noncomputable def c3472 : VerifiedNonhalting4 := ⟨c3472M,
  GhostNGram.check_neverHalts c3472M c3472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3472t_closed)⟩
noncomputable def c3473M : Machine 4 := unpackMachine4 9473839457
noncomputable def c3473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc0f0fc80cd00c8003f0340f10034f3000c0c3033f3f0d
noncomputable def c3473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3473t⟩
theorem c3473t_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473t.values = true := by
  decide +kernel
noncomputable def c3473 : VerifiedNonhalting4 := ⟨c3473M,
  GhostNGram.check_neverHalts c3473M c3473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3473t_closed)⟩
noncomputable def c3474M : Machine 4 := unpackMachine4 9537839457
noncomputable def c3474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3f2000c00d00c0cfc03c7c0d
noncomputable def c3474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3474t⟩
theorem c3474t_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474t.values = true := by
  decide +kernel
noncomputable def c3474 : VerifiedNonhalting4 := ⟨c3474M,
  GhostNGram.check_neverHalts c3474M c3474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3474t_closed)⟩
noncomputable def c3475M : Machine 4 := unpackMachine4 9665839457
noncomputable def c3475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034ffc03c400d33c0ff000c0c303cc0cfc
noncomputable def c3475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f00cc333303ffcd0337ccd0f343f2
noncomputable def c3475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3475tl c3475tr
noncomputable def c3475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3475t⟩
theorem c3475tl_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tl.values = true := by
  decide +kernel
theorem c3475tr_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tr.values = true := by
  decide +kernel
theorem c3475t_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3475tl c3475tr (by decide +kernel) c3475tl_closed c3475tr_closed
noncomputable def c3475 : VerifiedNonhalting4 := ⟨c3475M,
  GhostNGram.check_neverHalts c3475M c3475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3475t_closed)⟩
noncomputable def c3476M : Machine 4 := unpackMachine4 9857839457
noncomputable def c3476t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0330c03c00330c0ccf03300034f00d000c030fc003c403f2
noncomputable def c3476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3476t⟩
theorem c3476t_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476t.values = true := by
  decide +kernel
noncomputable def c3476 : VerifiedNonhalting4 := ⟨c3476M,
  GhostNGram.check_neverHalts c3476M c3476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3476t_closed)⟩
noncomputable def c3477M : Machine 4 := unpackMachine4 9985839457
noncomputable def c3477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f00ccc0fff37f0df3343f200340f10fc4cfc00c00f03ff3c0d
noncomputable def c3477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3477t⟩
theorem c3477t_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477t.values = true := by
  decide +kernel
noncomputable def c3477 : VerifiedNonhalting4 := ⟨c3477M,
  GhostNGram.check_neverHalts c3477M c3477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3477t_closed)⟩
noncomputable def c3478M : Machine 4 := unpackMachine4 10049839457
noncomputable def c3478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3f200cc00d00c0cfc03c7c0d
noncomputable def c3478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3478t⟩
theorem c3478t_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478t.values = true := by
  decide +kernel
noncomputable def c3478 : VerifiedNonhalting4 := ⟨c3478M,
  GhostNGram.check_neverHalts c3478M c3478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3478t_closed)⟩
noncomputable def c3479M : Machine 4 := unpackMachine4 10177839457
noncomputable def c3479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0fccc0f00cffcd0fc80f3fc3400df034ffc00c0cfc03c7ccd
noncomputable def c3479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3479t⟩
theorem c3479t_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479t.values = true := by
  decide +kernel
noncomputable def c3479 : VerifiedNonhalting4 := ⟨c3479M,
  GhostNGram.check_neverHalts c3479M c3479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3479t_closed)⟩
noncomputable def c3480M : Machine 4 := unpackMachine4 10245039457
noncomputable def c3480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0fc800e03c403033f3c0d
noncomputable def c3480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3480t⟩
theorem c3480t_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480t.values = true := by
  decide +kernel
noncomputable def c3480 : VerifiedNonhalting4 := ⟨c3480M,
  GhostNGram.check_neverHalts c3480M c3480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3480t_closed)⟩
noncomputable def c3481M : Machine 4 := unpackMachine4 10261039457
noncomputable def c3481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0fc800e03c403033f3c0d
noncomputable def c3481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3481t⟩
theorem c3481t_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481t.values = true := by
  decide +kernel
noncomputable def c3481 : VerifiedNonhalting4 := ⟨c3481M,
  GhostNGram.check_neverHalts c3481M c3481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3481t_closed)⟩
noncomputable def c3482M : Machine 4 := unpackMachine4 10293039457
noncomputable def c3482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f0fcbccdff3403ef0340f10fc4cfc00c00f03ff3f0d
noncomputable def c3482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3482t⟩
theorem c3482t_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482t.values = true := by
  decide +kernel
noncomputable def c3482 : VerifiedNonhalting4 := ⟨c3482M,
  GhostNGram.check_neverHalts c3482M c3482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3482t_closed)⟩
noncomputable def c3483M : Machine 4 := unpackMachine4 10296239457
noncomputable def c3483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0fc803e03c403033f3c0d
noncomputable def c3483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3483t⟩
theorem c3483t_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483t.values = true := by
  decide +kernel
noncomputable def c3483 : VerifiedNonhalting4 := ⟨c3483M,
  GhostNGram.check_neverHalts c3483M c3483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3483t_closed)⟩
noncomputable def c3484M : Machine 4 := unpackMachine4 10299439457
noncomputable def c3484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f037f3103c7cf133f0ffc00c0c3c3cf3c31
noncomputable def c3484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c3fe3ff8c0f0fc803ef337fcd03c8cfe
noncomputable def c3484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3484tl c3484tr
noncomputable def c3484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3484t⟩
theorem c3484tl_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484tl.values = true := by
  decide +kernel
theorem c3484tr_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484tr.values = true := by
  decide +kernel
theorem c3484t_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3484tl c3484tr (by decide +kernel) c3484tl_closed c3484tr_closed
noncomputable def c3484 : VerifiedNonhalting4 := ⟨c3484M,
  GhostNGram.check_neverHalts c3484M c3484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3484t_closed)⟩
noncomputable def c3485M : Machine 4 := unpackMachine4 11585839457
noncomputable def c3485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003fc0d00c0cfc03c43f2
noncomputable def c3485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3485t⟩
theorem c3485t_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485t.values = true := by
  decide +kernel
noncomputable def c3485 : VerifiedNonhalting4 := ⟨c3485M,
  GhostNGram.check_neverHalts c3485M c3485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3485t_closed)⟩
noncomputable def c3486M : Machine 4 := unpackMachine4 11777839457
noncomputable def c3486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003fc0d00c0cfc03c43f2
noncomputable def c3486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3486t⟩
theorem c3486t_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486t.values = true := by
  decide +kernel
noncomputable def c3486 : VerifiedNonhalting4 := ⟨c3486M,
  GhostNGram.check_neverHalts c3486M c3486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3486t_closed)⟩
noncomputable def c3487M : Machine 4 := unpackMachine4 11905839457
noncomputable def c3487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003fc0d00c0cfc03c43f2
noncomputable def c3487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3487t⟩
theorem c3487t_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487t.values = true := by
  decide +kernel
noncomputable def c3487 : VerifiedNonhalting4 := ⟨c3487M,
  GhostNGram.check_neverHalts c3487M c3487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3487t_closed)⟩
noncomputable def c3488M : Machine 4 := unpackMachine4 12033839457
noncomputable def c3488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f000c0320fc8303fc340f1f034f3000c0c3033f00cd
noncomputable def c3488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3488t⟩
theorem c3488t_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488t.values = true := by
  decide +kernel
noncomputable def c3488 : VerifiedNonhalting4 := ⟨c3488M,
  GhostNGram.check_neverHalts c3488M c3488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3488t_closed)⟩
noncomputable def c3489M : Machine 4 := unpackMachine4 12097839457
noncomputable def c3489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003fc0d00c0cfc03c43f2
noncomputable def c3489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3489t⟩
theorem c3489t_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489t.values = true := by
  decide +kernel
noncomputable def c3489 : VerifiedNonhalting4 := ⟨c3489M,
  GhostNGram.check_neverHalts c3489M c3489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3489t_closed)⟩
noncomputable def c3490M : Machine 4 := unpackMachine4 12225839457
noncomputable def c3490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34ffc03c7c0d33c0ff000c0c303cc0cfc
noncomputable def c3490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0ccc00f303c3f2f3343cdff34033
noncomputable def c3490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3490tl c3490tr
noncomputable def c3490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3490t⟩
theorem c3490tl_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tl.values = true := by
  decide +kernel
theorem c3490tr_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tr.values = true := by
  decide +kernel
theorem c3490t_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3490tl c3490tr (by decide +kernel) c3490tl_closed c3490tr_closed
noncomputable def c3490 : VerifiedNonhalting4 := ⟨c3490M,
  GhostNGram.check_neverHalts c3490M c3490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3490t_closed)⟩
noncomputable def c3491M : Machine 4 := unpackMachine4 12353839457
noncomputable def c3491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d3334ffc03c7c0df3c3ff000c3c30fcc0cfc
noncomputable def c3491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c00f303c30f3cc83f23f37fcd30c8033
noncomputable def c3491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3491tl c3491tr
noncomputable def c3491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3491t⟩
theorem c3491tl_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tl.values = true := by
  decide +kernel
theorem c3491tr_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tr.values = true := by
  decide +kernel
theorem c3491t_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3491tl c3491tr (by decide +kernel) c3491tl_closed c3491tr_closed
noncomputable def c3491 : VerifiedNonhalting4 := ⟨c3491M,
  GhostNGram.check_neverHalts c3491M c3491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3491t_closed)⟩
noncomputable def c3492M : Machine 4 := unpackMachine4 12417839457
noncomputable def c3492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc33f0cc00ff0343f200c0cfc03c4033
noncomputable def c3492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3492t⟩
theorem c3492t_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492t.values = true := by
  decide +kernel
noncomputable def c3492 : VerifiedNonhalting4 := ⟨c3492M,
  GhostNGram.check_neverHalts c3492M c3492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3492t_closed)⟩
noncomputable def c3493M : Machine 4 := unpackMachine4 12545839457
noncomputable def c3493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f003cc0f0fcbccdff34033f0340f10fc4cfc00c00f03ff3f0d
noncomputable def c3493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3493t⟩
theorem c3493t_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493t.values = true := by
  decide +kernel
noncomputable def c3493 : VerifiedNonhalting4 := ⟨c3493M,
  GhostNGram.check_neverHalts c3493M c3493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3493t_closed)⟩
noncomputable def c3494M : Machine 4 := unpackMachine4 12609839457
noncomputable def c3494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c033003fc0d00c0cfc03c43f2
noncomputable def c3494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3494t⟩
theorem c3494t_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494t.values = true := by
  decide +kernel
noncomputable def c3494 : VerifiedNonhalting4 := ⟨c3494M,
  GhostNGram.check_neverHalts c3494M c3494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3494t_closed)⟩
noncomputable def c3495M : Machine 4 := unpackMachine4 12737839457
noncomputable def c3495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f003cc0f03cc3f200cc3f3f337c0dfc34ffc00c0cfc03c7fcd
noncomputable def c3495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3495t⟩
theorem c3495t_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495t.values = true := by
  decide +kernel
noncomputable def c3495 : VerifiedNonhalting4 := ⟨c3495M,
  GhostNGram.check_neverHalts c3495M c3495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3495t_closed)⟩
noncomputable def c3496M : Machine 4 := unpackMachine4 14145839457
noncomputable def c3496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc03c4ff0ffc0cfc33c3cf000c3c3003c03f0
noncomputable def c3496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc3f20c0cc3f0f34fcdf034ccdf337fcd
noncomputable def c3496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3496tl c3496tr
noncomputable def c3496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3496t⟩
theorem c3496tl_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496tl.values = true := by
  decide +kernel
theorem c3496tr_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496tr.values = true := by
  decide +kernel
theorem c3496t_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3496tl c3496tr (by decide +kernel) c3496tl_closed c3496tr_closed
noncomputable def c3496 : VerifiedNonhalting4 := ⟨c3496M,
  GhostNGram.check_neverHalts c3496M c3496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3496t_closed)⟩
noncomputable def c3497M : Machine 4 := unpackMachine4 14209839457
noncomputable def c3497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4cfc3ff00f1f3c0ff000c3c3033c3ff0
noncomputable def c3497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30330fc33f3f37fcd3337ccd0f343f2
noncomputable def c3497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3497tl c3497tr
noncomputable def c3497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3497t⟩
theorem c3497tl_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tl.values = true := by
  decide +kernel
theorem c3497tr_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tr.values = true := by
  decide +kernel
theorem c3497t_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3497tl c3497tr (by decide +kernel) c3497tl_closed c3497tr_closed
noncomputable def c3497 : VerifiedNonhalting4 := ⟨c3497M,
  GhostNGram.check_neverHalts c3497M c3497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3497t_closed)⟩
noncomputable def c3498M : Machine 4 := unpackMachine4 14273839457
noncomputable def c3498t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc033f00f3403f203c0c00f13c03430f0000c0f0300c3f030cd
noncomputable def c3498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3498t⟩
theorem c3498t_closed : every (GhostNGram.checkLocal c3498M c3498S 2) c3498t.values = true := by
  decide +kernel
noncomputable def c3498 : VerifiedNonhalting4 := ⟨c3498M,
  GhostNGram.check_neverHalts c3498M c3498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3498t_closed)⟩
noncomputable def c3499M : Machine 4 := unpackMachine4 14465839457
noncomputable def c3499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f037ff033f0ffc33c3cf000c3c30fcc0ff0
noncomputable def c3499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30330fc33f3f37fcd3337ccd0f343f2
noncomputable def c3499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3499tl c3499tr
noncomputable def c3499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3499t⟩
theorem c3499tl_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499tl.values = true := by
  decide +kernel
theorem c3499tr_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499tr.values = true := by
  decide +kernel
theorem c3499t_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3499tl c3499tr (by decide +kernel) c3499tl_closed c3499tr_closed
noncomputable def c3499 : VerifiedNonhalting4 := ⟨c3499M,
  GhostNGram.check_neverHalts c3499M c3499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3499t_closed)⟩
noncomputable def c3500M : Machine 4 := unpackMachine4 14593839457
noncomputable def c3500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1f034cfc3fc3ff03ff3f3033c3c3000c0c303cc3cf0
noncomputable def c3500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f0fc830330fcfcdff37ccd0334ccd0f34032
noncomputable def c3500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3500tl c3500tr
noncomputable def c3500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3500t⟩
theorem c3500tl_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500tl.values = true := by
  decide +kernel
theorem c3500tr_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500tr.values = true := by
  decide +kernel
theorem c3500t_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3500tl c3500tr (by decide +kernel) c3500tl_closed c3500tr_closed
noncomputable def c3500 : VerifiedNonhalting4 := ⟨c3500M,
  GhostNGram.check_neverHalts c3500M c3500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3500t_closed)⟩
noncomputable def c3501M : Machine 4 := unpackMachine4 14657839457
noncomputable def c3501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f037ff033f0ffc33c3cf000c3c30fcc0ff0
noncomputable def c3501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc0030c0cc3f3f37fcd3337ccd0f343f2
noncomputable def c3501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3501tl c3501tr
noncomputable def c3501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3501t⟩
theorem c3501tl_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501tl.values = true := by
  decide +kernel
theorem c3501tr_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501tr.values = true := by
  decide +kernel
theorem c3501t_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3501tl c3501tr (by decide +kernel) c3501tl_closed c3501tr_closed
noncomputable def c3501 : VerifiedNonhalting4 := ⟨c3501M,
  GhostNGram.check_neverHalts c3501M c3501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3501t_closed)⟩
noncomputable def c3502M : Machine 4 := unpackMachine4 14785839457
noncomputable def c3502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cfc3ff00f1f3c0ff000c3c3033c3ff0
noncomputable def c3502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccc3f0cfffcdf3343cd3f343f2
noncomputable def c3502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3502tl c3502tr
noncomputable def c3502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3502t⟩
theorem c3502tl_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502tl.values = true := by
  decide +kernel
theorem c3502tr_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502tr.values = true := by
  decide +kernel
theorem c3502t_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3502tl c3502tr (by decide +kernel) c3502tl_closed c3502tr_closed
noncomputable def c3502 : VerifiedNonhalting4 := ⟨c3502M,
  GhostNGram.check_neverHalts c3502M c3502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3502t_closed)⟩
noncomputable def c3503M : Machine 4 := unpackMachine4 14913839457
noncomputable def c3503tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc033f03cfc3f3f00c3c0f0f0000c0f030fc0c3f0f0
noncomputable def c3503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334f00dfc03430cd3cff0fffcfffc030fc3c3f000f1
noncomputable def c3503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c3503tll c3503tlr
noncomputable def c3503trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc8ffcdfff3403f2fcf340fcd00f3433cd3cf343fcd
noncomputable def c3503trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f3ccfc0f3f0fcfc033f03ccc303f3c0fc333f
noncomputable def c3503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c3503trl c3503trr
noncomputable def c3503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c3503tl c3503tr
noncomputable def c3503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3503t⟩
theorem c3503tll_closed : every (GhostNGram.checkLocal c3503M c3503S 2) c3503tll.values = true := by
  decide +kernel
theorem c3503tlr_closed : every (GhostNGram.checkLocal c3503M c3503S 2) c3503tlr.values = true := by
  decide +kernel
theorem c3503tl_closed : every (GhostNGram.checkLocal c3503M c3503S 2) c3503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c3503tll c3503tlr (by decide +kernel) c3503tll_closed c3503tlr_closed
theorem c3503trl_closed : every (GhostNGram.checkLocal c3503M c3503S 2) c3503trl.values = true := by
  decide +kernel
theorem c3503trr_closed : every (GhostNGram.checkLocal c3503M c3503S 2) c3503trr.values = true := by
  decide +kernel
theorem c3503tr_closed : every (GhostNGram.checkLocal c3503M c3503S 2) c3503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c3503trl c3503trr (by decide +kernel) c3503trl_closed c3503trr_closed
theorem c3503t_closed : every (GhostNGram.checkLocal c3503M c3503S 2) c3503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c3503tl c3503tr (by decide +kernel) c3503tl_closed c3503tr_closed
noncomputable def c3503 : VerifiedNonhalting4 := ⟨c3503M,
  GhostNGram.check_neverHalts c3503M c3503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3503t_closed)⟩
noncomputable def c3504M : Machine 4 := unpackMachine4 15105839457
noncomputable def c3504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f1ffc0cfc3ff0cf0f3c3f3000c3c3003c0ff0
noncomputable def c3504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc3f20cccc3f0f34fcdfc34ccdf337fcd
noncomputable def c3504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3504tl c3504tr
noncomputable def c3504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3504t⟩
theorem c3504tl_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504tl.values = true := by
  decide +kernel
theorem c3504tr_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504tr.values = true := by
  decide +kernel
theorem c3504t_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3504tl c3504tr (by decide +kernel) c3504tl_closed c3504tr_closed
noncomputable def c3504 : VerifiedNonhalting4 := ⟨c3504M,
  GhostNGram.check_neverHalts c3504M c3504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3504t_closed)⟩
noncomputable def c3505M : Machine 4 := unpackMachine4 15169839457
noncomputable def c3505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f037ff033f0ffc33c3cf000c3c30fcc0ff0
noncomputable def c3505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc33330fc33f3f37fcd3337ccd0f343f2
noncomputable def c3505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3505tl c3505tr
noncomputable def c3505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3505t⟩
theorem c3505tl_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505tl.values = true := by
  decide +kernel
theorem c3505tr_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505tr.values = true := by
  decide +kernel
theorem c3505t_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3505tl c3505tr (by decide +kernel) c3505tl_closed c3505tr_closed
noncomputable def c3505 : VerifiedNonhalting4 := ⟨c3505M,
  GhostNGram.check_neverHalts c3505M c3505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3505t_closed)⟩
noncomputable def c3506M : Machine 4 := unpackMachine4 15297839457
noncomputable def c3506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037f0d33f0ffc03c7cf03fc3f3000c3c3033c3ff0
noncomputable def c3506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc0f30fccc3fff343f2f3343cd3f34333
noncomputable def c3506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3506tl c3506tr
noncomputable def c3506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3506t⟩
theorem c3506tl_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506tl.values = true := by
  decide +kernel
theorem c3506tr_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506tr.values = true := by
  decide +kernel
theorem c3506t_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3506tl c3506tr (by decide +kernel) c3506tl_closed c3506tr_closed
noncomputable def c3506 : VerifiedNonhalting4 := ⟨c3506M,
  GhostNGram.check_neverHalts c3506M c3506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3506t_closed)⟩
noncomputable def c3507M : Machine 4 := unpackMachine4 15381039457
noncomputable def c3507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7f3103c4cf133f0ffc00c03300cf3c31
noncomputable def c3507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3ce3f38c3fff343f2f037f0df334cce
noncomputable def c3507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3507tl c3507tr
noncomputable def c3507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3507t⟩
theorem c3507tl_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tl.values = true := by
  decide +kernel
theorem c3507tr_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tr.values = true := by
  decide +kernel
theorem c3507t_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3507tl c3507tr (by decide +kernel) c3507tl_closed c3507tr_closed
noncomputable def c3507 : VerifiedNonhalting4 := ⟨c3507M,
  GhostNGram.check_neverHalts c3507M c3507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3507t_closed)⟩
noncomputable def c3508M : Machine 4 := unpackMachine4 15403439457
noncomputable def c3508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdf0cbcf1f034ccdf0c40f100c3c3033f0cf1
noncomputable def c3508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0ff8ffef0f8cfef3fbffe
noncomputable def c3508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3508tl c3508tr
noncomputable def c3508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3508t⟩
theorem c3508tl_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508tl.values = true := by
  decide +kernel
theorem c3508tr_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508tr.values = true := by
  decide +kernel
theorem c3508t_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3508tl c3508tr (by decide +kernel) c3508tl_closed c3508tr_closed
noncomputable def c3508 : VerifiedNonhalting4 := ⟨c3508M,
  GhostNGram.check_neverHalts c3508M c3508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3508t_closed)⟩
noncomputable def c3509M : Machine 4 := unpackMachine4 15413039457
noncomputable def c3509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff133c7cf10fc4ffcf0c4cfc00c03f00ff00f1
noncomputable def c3509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc3fe3ff8c3fff343f23337ccd3f34cfe
noncomputable def c3509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3509tl c3509tr
noncomputable def c3509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3509t⟩
theorem c3509tl_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509tl.values = true := by
  decide +kernel
theorem c3509tr_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509tr.values = true := by
  decide +kernel
theorem c3509t_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3509tl c3509tr (by decide +kernel) c3509tl_closed c3509tr_closed
noncomputable def c3509 : VerifiedNonhalting4 := ⟨c3509M,
  GhostNGram.check_neverHalts c3509M c3509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3509t_closed)⟩
noncomputable def c3510M : Machine 4 := unpackMachine4 16645039457
noncomputable def c3510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c323337ccdc3c7c3103c7c0df3f3c3c33f003c00c3c30c0f0c31
noncomputable def c3510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ffcce30fc33fc33bff2033b3f2f3c83f23fc8cce
noncomputable def c3510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3510tl c3510tr
noncomputable def c3510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3510t⟩
theorem c3510tl_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510tl.values = true := by
  decide +kernel
theorem c3510tr_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510tr.values = true := by
  decide +kernel
theorem c3510t_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3510tl c3510tr (by decide +kernel) c3510tl_closed c3510tr_closed
noncomputable def c3510 : VerifiedNonhalting4 := ⟨c3510M,
  GhostNGram.check_neverHalts c3510M c3510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3510t_closed)⟩
noncomputable def c3511M : Machine 4 := unpackMachine4 16654639457
noncomputable def c3511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8cf2f337c0d3334c3203c7cfcf0c7c3c00c3c3033f30f1
noncomputable def c3511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f30ffc3fccfcccef338ff20fcb3f2ffcb03f
noncomputable def c3511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3511tl c3511tr
noncomputable def c3511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3511t⟩
theorem c3511tl_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511tl.values = true := by
  decide +kernel
theorem c3511tr_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511tr.values = true := by
  decide +kernel
theorem c3511t_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3511tl c3511tr (by decide +kernel) c3511tl_closed c3511tr_closed
noncomputable def c3511 : VerifiedNonhalting4 := ⟨c3511M,
  GhostNGram.check_neverHalts c3511M c3511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3511t_closed)⟩
noncomputable def c3512M : Machine 4 := unpackMachine4 16661039457
noncomputable def c3512tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c33f3c3c0cf0f3cfcc3cf000c3c300cc3ff0
noncomputable def c3512tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf13fc7ff1fcc40f13ff3ffcf0c4cf1
noncomputable def c3512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3512tll c3512tlr
noncomputable def c3512trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8cf2f3c83f2ff37c323337ccd3f37f32
noncomputable def c3512trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3f3bfce333bcce0f38c3f
noncomputable def c3512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3512trl c3512trr
noncomputable def c3512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3512tl c3512tr
noncomputable def c3512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3512t⟩
theorem c3512tll_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tll.values = true := by
  decide +kernel
theorem c3512tlr_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tlr.values = true := by
  decide +kernel
theorem c3512tl_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3512tll c3512tlr (by decide +kernel) c3512tll_closed c3512tlr_closed
theorem c3512trl_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512trl.values = true := by
  decide +kernel
theorem c3512trr_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512trr.values = true := by
  decide +kernel
theorem c3512tr_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3512trl c3512trr (by decide +kernel) c3512trl_closed c3512trr_closed
theorem c3512t_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3512tl c3512tr (by decide +kernel) c3512tl_closed c3512tr_closed
noncomputable def c3512 : VerifiedNonhalting4 := ⟨c3512M,
  GhostNGram.check_neverHalts c3512M c3512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3512t_closed)⟩
noncomputable def c3513M : Machine 4 := unpackMachine4 16664239457
noncomputable def c3513tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf13c034f0fcfc3f3f031fc3c3f03c000c3f0303c3c030fc
noncomputable def c3513tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0320ccc8f3cdfcf34f0323c337f0cd0cc34f30dfcc3433cd
noncomputable def c3513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c3513tll c3513tlr
noncomputable def c3513trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f3c0fff3f23c33bf0ce00fc833f2fccc8f0f2fc3c8f3f2
noncomputable def c3513trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff33f03cfc3f3fff0fc333f030fc3c3f3f0fcf33f
noncomputable def c3513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c3513trl c3513trr
noncomputable def c3513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c3513tl c3513tr
noncomputable def c3513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c3513t⟩
theorem c3513tll_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513tll.values = true := by
  decide +kernel
theorem c3513tlr_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513tlr.values = true := by
  decide +kernel
theorem c3513tl_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c3513tll c3513tlr (by decide +kernel) c3513tll_closed c3513tlr_closed
theorem c3513trl_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513trl.values = true := by
  decide +kernel
theorem c3513trr_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513trr.values = true := by
  decide +kernel
theorem c3513tr_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c3513trl c3513trr (by decide +kernel) c3513trl_closed c3513trr_closed
theorem c3513t_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c3513tl c3513tr (by decide +kernel) c3513tl_closed c3513tr_closed
noncomputable def c3513 : VerifiedNonhalting4 := ⟨c3513M,
  GhostNGram.check_neverHalts c3513M c3513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3513t_closed)⟩
noncomputable def c3514M : Machine 4 := unpackMachine4 16670639457
noncomputable def c3514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccd33f3c3100c3c30f0f00f1
noncomputable def c3514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffccef3c83f23338c3f
noncomputable def c3514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3514tl c3514tr
noncomputable def c3514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3514t⟩
theorem c3514tl_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514tl.values = true := by
  decide +kernel
theorem c3514tr_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514tr.values = true := by
  decide +kernel
theorem c3514t_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3514tl c3514tr (by decide +kernel) c3514tl_closed c3514tr_closed
noncomputable def c3514 : VerifiedNonhalting4 := ⟨c3514M,
  GhostNGram.check_neverHalts c3514M c3514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3514t_closed)⟩
noncomputable def c3515M : Machine 4 := unpackMachine4 16677039457
noncomputable def c3515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccd33f3c3100c3c30f0f00f1
noncomputable def c3515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcfef3c83f233f8c3f
noncomputable def c3515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3515tl c3515tr
noncomputable def c3515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3515t⟩
theorem c3515tl_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515tl.values = true := by
  decide +kernel
theorem c3515tr_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515tr.values = true := by
  decide +kernel
theorem c3515t_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3515tl c3515tr (by decide +kernel) c3515tl_closed c3515tr_closed
noncomputable def c3515 : VerifiedNonhalting4 := ⟨c3515M,
  GhostNGram.check_neverHalts c3515M c3515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3515t_closed)⟩
noncomputable def c3516M : Machine 4 := unpackMachine4 16680239457
noncomputable def c3516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccd33f3c3100c3c30f0f00f1
noncomputable def c3516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcfef3c83f233f8c3f
noncomputable def c3516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3516tl c3516tr
noncomputable def c3516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3516t⟩
theorem c3516tl_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516tl.values = true := by
  decide +kernel
theorem c3516tr_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516tr.values = true := by
  decide +kernel
theorem c3516t_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3516tl c3516tr (by decide +kernel) c3516tl_closed c3516tr_closed
noncomputable def c3516 : VerifiedNonhalting4 := ⟨c3516M,
  GhostNGram.check_neverHalts c3516M c3516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3516t_closed)⟩
noncomputable def c3517M : Machine 4 := unpackMachine4 16683439457
noncomputable def c3517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccd33f3c3100c3c30f0f00f1
noncomputable def c3517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33fbcfef3c83f2f0f8c3f
noncomputable def c3517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3517tl c3517tr
noncomputable def c3517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3517t⟩
theorem c3517tl_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517tl.values = true := by
  decide +kernel
theorem c3517tr_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517tr.values = true := by
  decide +kernel
theorem c3517t_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3517tl c3517tr (by decide +kernel) c3517tl_closed c3517tr_closed
noncomputable def c3517 : VerifiedNonhalting4 := ⟨c3517M,
  GhostNGram.check_neverHalts c3517M c3517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3517t_closed)⟩
noncomputable def c3518M : Machine 4 := unpackMachine4 16686639457
noncomputable def c3518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccd33f3c3100c3c30f0f00f1
noncomputable def c3518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcfef3c83f233f8c3f
noncomputable def c3518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3518tl c3518tr
noncomputable def c3518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3518t⟩
theorem c3518tl_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518tl.values = true := by
  decide +kernel
theorem c3518tr_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518tr.values = true := by
  decide +kernel
theorem c3518t_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3518tl c3518tr (by decide +kernel) c3518tl_closed c3518tr_closed
noncomputable def c3518 : VerifiedNonhalting4 := ⟨c3518M,
  GhostNGram.check_neverHalts c3518M c3518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3518t_closed)⟩
noncomputable def c3519M : Machine 4 := unpackMachine4 16693039457
noncomputable def c3519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3337ffcf0c40f133f03fc00c3c30f0f0ffc
noncomputable def c3519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0fc8cfef0c8cf2f3cbcfe
noncomputable def c3519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3519tl c3519tr
noncomputable def c3519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3519t⟩
theorem c3519tl_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519tl.values = true := by
  decide +kernel
theorem c3519tr_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519tr.values = true := by
  decide +kernel
theorem c3519t_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3519tl c3519tr (by decide +kernel) c3519tl_closed c3519tr_closed
noncomputable def c3519 : VerifiedNonhalting4 := ⟨c3519M,
  GhostNGram.check_neverHalts c3519M c3519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3519t_closed)⟩
noncomputable def c3520M : Machine 4 := unpackMachine4 16696239457
noncomputable def c3520tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c7f0fcfc0c430fc000c3f030fc0f0f0fc
noncomputable def c3520tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cbf3cd3c0c833cdfc034f0cdfc334f3cd
noncomputable def c3520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c3520tll c3520tlr
noncomputable def c3520trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcf0fefc3f8f3f2fc3c803f20cfcbf3f2
noncomputable def c3520trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33ffc0fc333f3ccfc0f3f
noncomputable def c3520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c3520trl c3520trr
noncomputable def c3520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c3520tl c3520tr
noncomputable def c3520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3520t⟩
theorem c3520tll_closed : every (GhostNGram.checkLocal c3520M c3520S 2) c3520tll.values = true := by
  decide +kernel
theorem c3520tlr_closed : every (GhostNGram.checkLocal c3520M c3520S 2) c3520tlr.values = true := by
  decide +kernel
theorem c3520tl_closed : every (GhostNGram.checkLocal c3520M c3520S 2) c3520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c3520tll c3520tlr (by decide +kernel) c3520tll_closed c3520tlr_closed
theorem c3520trl_closed : every (GhostNGram.checkLocal c3520M c3520S 2) c3520trl.values = true := by
  decide +kernel
theorem c3520trr_closed : every (GhostNGram.checkLocal c3520M c3520S 2) c3520trr.values = true := by
  decide +kernel
theorem c3520tr_closed : every (GhostNGram.checkLocal c3520M c3520S 2) c3520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c3520trl c3520trr (by decide +kernel) c3520trl_closed c3520trr_closed
theorem c3520t_closed : every (GhostNGram.checkLocal c3520M c3520S 2) c3520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c3520tl c3520tr (by decide +kernel) c3520tl_closed c3520tr_closed
noncomputable def c3520 : VerifiedNonhalting4 := ⟨c3520M,
  GhostNGram.check_neverHalts c3520M c3520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3520t_closed)⟩
noncomputable def c3521M : Machine 4 := unpackMachine4 16699439457
noncomputable def c3521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff37c3233340f1f037ccdfff3cfc3ff3c3c00c3c3033f3c31
noncomputable def c3521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffffe30fc33f0ff8cfef3f8ff2f3c83f2ffc8ffe
noncomputable def c3521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3521tl c3521tr
noncomputable def c3521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3521t⟩
theorem c3521tl_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521tl.values = true := by
  decide +kernel
theorem c3521tr_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521tr.values = true := by
  decide +kernel
theorem c3521t_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3521tl c3521tr (by decide +kernel) c3521tl_closed c3521tr_closed
noncomputable def c3521 : VerifiedNonhalting4 := ⟨c3521M,
  GhostNGram.check_neverHalts c3521M c3521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3521t_closed)⟩
noncomputable def c3522M : Machine 4 := unpackMachine4 16702639457
noncomputable def c3522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233cbc0d3337ccd33f3c3100c3c30f0f00f1
noncomputable def c3522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcf3ffcfc3ff30ffc3f0fc8cfef3f833f
noncomputable def c3522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3522tl c3522tr
noncomputable def c3522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3522t⟩
theorem c3522tl_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522tl.values = true := by
  decide +kernel
theorem c3522tr_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522tr.values = true := by
  decide +kernel
theorem c3522t_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3522tl c3522tr (by decide +kernel) c3522tl_closed c3522tr_closed
noncomputable def c3522 : VerifiedNonhalting4 := ⟨c3522M,
  GhostNGram.check_neverHalts c3522M c3522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3522t_closed)⟩
noncomputable def c3523M : Machine 4 := unpackMachine4 18177839457
noncomputable def c3523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f000cff2ffcb0030fcb0f1f037cfc00c0cfc03c73f2
noncomputable def c3523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3523t⟩
theorem c3523t_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523t.values = true := by
  decide +kernel
noncomputable def c3523 : VerifiedNonhalting4 := ⟨c3523M,
  GhostNGram.check_neverHalts c3523M c3523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3523t_closed)⟩
noncomputable def c3524M : Machine 4 := unpackMachine4 18497839457
noncomputable def c3524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0fcbc0303c403033f3c0d
noncomputable def c3524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3524t⟩
theorem c3524t_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524t.values = true := by
  decide +kernel
noncomputable def c3524 : VerifiedNonhalting4 := ⟨c3524M,
  GhostNGram.check_neverHalts c3524M c3524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3524t_closed)⟩
noncomputable def c3525M : Machine 4 := unpackMachine4 18817839457
noncomputable def c3525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330ffc0d00c0cfc03c43f2
noncomputable def c3525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3525t⟩
theorem c3525t_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525t.values = true := by
  decide +kernel
noncomputable def c3525 : VerifiedNonhalting4 := ⟨c3525M,
  GhostNGram.check_neverHalts c3525M c3525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3525t_closed)⟩
noncomputable def c3526M : Machine 4 := unpackMachine4 18945839457
noncomputable def c3526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0fcbc3303c403033f3c0d
noncomputable def c3526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3526t⟩
theorem c3526t_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526t.values = true := by
  decide +kernel
noncomputable def c3526 : VerifiedNonhalting4 := ⟨c3526M,
  GhostNGram.check_neverHalts c3526M c3526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3526t_closed)⟩
noncomputable def c3527M : Machine 4 := unpackMachine4 19009839457
noncomputable def c3527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff34ccdf3343cd03c7c0d00c0cfc3ff3f0d
noncomputable def c3527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cffff330fc33f33cfcf3f0cc333fcccff3
noncomputable def c3527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3527tl c3527tr
noncomputable def c3527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3527t⟩
theorem c3527tl_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527tl.values = true := by
  decide +kernel
theorem c3527tr_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527tr.values = true := by
  decide +kernel
theorem c3527t_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3527tl c3527tr (by decide +kernel) c3527tl_closed c3527tr_closed
noncomputable def c3527 : VerifiedNonhalting4 := ⟨c3527M,
  GhostNGram.check_neverHalts c3527M c3527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3527t_closed)⟩
noncomputable def c3528M : Machine 4 := unpackMachine4 19137839457
noncomputable def c3528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccfff0343f200c0cfc03c7c33
noncomputable def c3528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3528t⟩
theorem c3528t_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528t.values = true := by
  decide +kernel
noncomputable def c3528 : VerifiedNonhalting4 := ⟨c3528M,
  GhostNGram.check_neverHalts c3528M c3528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3528t_closed)⟩
noncomputable def c3529M : Machine 4 := unpackMachine4 20481839457
noncomputable def c3529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10fc4cfc00c00f003f0ffc
noncomputable def c3529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fffcd3c37f0df3343f2
noncomputable def c3529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3529tl c3529tr
noncomputable def c3529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3529t⟩
theorem c3529tl_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529tl.values = true := by
  decide +kernel
theorem c3529tr_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529tr.values = true := by
  decide +kernel
theorem c3529t_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3529tl c3529tr (by decide +kernel) c3529tl_closed c3529tr_closed
noncomputable def c3529 : VerifiedNonhalting4 := ⟨c3529M,
  GhostNGram.check_neverHalts c3529M c3529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3529t_closed)⟩
noncomputable def c3530M : Machine 4 := unpackMachine4 21825839457
noncomputable def c3530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc30330fffcd0337ccd0fcbc0d03c43f133f003003c03f03ff3f0d
noncomputable def c3530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3530t⟩
theorem c3530t_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530t.values = true := by
  decide +kernel
noncomputable def c3530 : VerifiedNonhalting4 := ⟨c3530M,
  GhostNGram.check_neverHalts c3530M c3530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3530t_closed)⟩
noncomputable def c3531M : Machine 4 := unpackMachine4 21889839457
noncomputable def c3531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f20c0fc0d00c0cfc03c40cd
noncomputable def c3531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3531t⟩
theorem c3531t_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531t.values = true := by
  decide +kernel
noncomputable def c3531 : VerifiedNonhalting4 := ⟨c3531M,
  GhostNGram.check_neverHalts c3531M c3531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3531t_closed)⟩
noncomputable def c3532M : Machine 4 := unpackMachine4 22017839457
noncomputable def c3532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc303030c03ff0340cd00c0cfc03c43f2
noncomputable def c3532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3532t⟩
theorem c3532t_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532t.values = true := by
  decide +kernel
noncomputable def c3532 : VerifiedNonhalting4 := ⟨c3532M,
  GhostNGram.check_neverHalts c3532M c3532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3532t_closed)⟩
noncomputable def c3533M : Machine 4 := unpackMachine4 22145839457
noncomputable def c3533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03343f20c0fc0d00c0cfc03c7f0d
noncomputable def c3533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3533t⟩
theorem c3533t_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533t.values = true := by
  decide +kernel
noncomputable def c3533 : VerifiedNonhalting4 := ⟨c3533M,
  GhostNGram.check_neverHalts c3533M c3533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3533t_closed)⟩
noncomputable def c3534M : Machine 4 := unpackMachine4 22273839457
noncomputable def c3534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc3f03340320fc80f1f034f3000c0c3033f3f0d
noncomputable def c3534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3534t⟩
theorem c3534t_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534t.values = true := by
  decide +kernel
noncomputable def c3534 : VerifiedNonhalting4 := ⟨c3534M,
  GhostNGram.check_neverHalts c3534M c3534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3534t_closed)⟩
noncomputable def c3535M : Machine 4 := unpackMachine4 22337839457
noncomputable def c3535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3f2000c303f037f0d00c0cfc03c40cd
noncomputable def c3535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3535t⟩
theorem c3535t_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535t.values = true := by
  decide +kernel
noncomputable def c3535 : VerifiedNonhalting4 := ⟨c3535M,
  GhostNGram.check_neverHalts c3535M c3535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3535t_closed)⟩
noncomputable def c3536M : Machine 4 := unpackMachine4 22465839457
noncomputable def c3536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc33330fffcdf3343cd0fcbf0d03c7c0d33f003033c0ff03ff00cd
noncomputable def c3536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3536t⟩
theorem c3536t_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536t.values = true := by
  decide +kernel
noncomputable def c3536 : VerifiedNonhalting4 := ⟨c3536M,
  GhostNGram.check_neverHalts c3536M c3536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3536t_closed)⟩
noncomputable def c3537M : Machine 4 := unpackMachine4 22657839457
noncomputable def c3537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfff3f30fc33333cfc3f3337f0d03340f100c0cfcf0343f2
noncomputable def c3537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3537t⟩
theorem c3537t_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537t.values = true := by
  decide +kernel
noncomputable def c3537 : VerifiedNonhalting4 := ⟨c3537M,
  GhostNGram.check_neverHalts c3537M c3537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3537t_closed)⟩
noncomputable def c3538M : Machine 4 := unpackMachine4 22785839457
noncomputable def c3538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0cccc3fff340cdf3343f2f0340f10fc4cfc00c00f03ff3f0d
noncomputable def c3538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3538t⟩
theorem c3538t_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538t.values = true := by
  decide +kernel
noncomputable def c3538 : VerifiedNonhalting4 := ⟨c3538M,
  GhostNGram.check_neverHalts c3538M c3538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3538t_closed)⟩
noncomputable def c3539M : Machine 4 := unpackMachine4 22849839457
noncomputable def c3539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03343f20ccfc0d00c0cfc03c7f0d
noncomputable def c3539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3539t⟩
theorem c3539t_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539t.values = true := by
  decide +kernel
noncomputable def c3539 : VerifiedNonhalting4 := ⟨c3539M,
  GhostNGram.check_neverHalts c3539M c3539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3539t_closed)⟩
noncomputable def c3540M : Machine 4 := unpackMachine4 22977839457
noncomputable def c3540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f0ccffcd0fc80f30337c0dfc34ffc00c0cfc03c7ccd
noncomputable def c3540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3540t⟩
theorem c3540t_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540t.values = true := by
  decide +kernel
noncomputable def c3540 : VerifiedNonhalting4 := ⟨c3540M,
  GhostNGram.check_neverHalts c3540M c3540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3540t_closed)⟩
noncomputable def c3541M : Machine 4 := unpackMachine4 23061039457
noncomputable def c3541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffc343f203380f100c033033f3c0d
noncomputable def c3541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3541t⟩
theorem c3541t_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541t.values = true := by
  decide +kernel
noncomputable def c3541 : VerifiedNonhalting4 := ⟨c3541M,
  GhostNGram.check_neverHalts c3541M c3541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3541t_closed)⟩
noncomputable def c3542M : Machine 4 := unpackMachine4 23083439457
noncomputable def c3542tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c3542tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337c0dfc34ccd03c7cf1fff3c31fcc7ff1
noncomputable def c3542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3542tll c3542tlr
noncomputable def c3542trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3e03cbcf2ff37c32fcc83f2
noncomputable def c3542trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3ffbffe03f8cfef3f8c3f
noncomputable def c3542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3542trl c3542trr
noncomputable def c3542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3542tl c3542tr
noncomputable def c3542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3542t⟩
theorem c3542tll_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tll.values = true := by
  decide +kernel
theorem c3542tlr_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tlr.values = true := by
  decide +kernel
theorem c3542tl_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3542tll c3542tlr (by decide +kernel) c3542tll_closed c3542tlr_closed
theorem c3542trl_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542trl.values = true := by
  decide +kernel
theorem c3542trr_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542trr.values = true := by
  decide +kernel
theorem c3542tr_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3542trl c3542trr (by decide +kernel) c3542trl_closed c3542trr_closed
theorem c3542t_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3542tl c3542tr (by decide +kernel) c3542tl_closed c3542tr_closed
noncomputable def c3542 : VerifiedNonhalting4 := ⟨c3542M,
  GhostNGram.check_neverHalts c3542M c3542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3542t_closed)⟩
noncomputable def c3543M : Machine 4 := unpackMachine4 23093039457
noncomputable def c3543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0fcbccdff340fef0340f10fc4cfc00c03f03ff3f0d
noncomputable def c3543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3543t⟩
theorem c3543t_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543t.values = true := by
  decide +kernel
noncomputable def c3543 : VerifiedNonhalting4 := ⟨c3543M,
  GhostNGram.check_neverHalts c3543M c3543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3543t_closed)⟩
noncomputable def c3544M : Machine 4 := unpackMachine4 23096239457
noncomputable def c3544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc3f2f337fcd03f83f1f034ffc00c0cfc03c7f0d
noncomputable def c3544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3544t⟩
theorem c3544t_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544t.values = true := by
  decide +kernel
noncomputable def c3544 : VerifiedNonhalting4 := ⟨c3544M,
  GhostNGram.check_neverHalts c3544M c3544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3544t_closed)⟩
noncomputable def c3545M : Machine 4 := unpackMachine4 24449839457
noncomputable def c3545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3030f0cc3ff0340cd00c0cfc03c43f2
noncomputable def c3545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3545t⟩
theorem c3545t_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545t.values = true := by
  decide +kernel
noncomputable def c3545 : VerifiedNonhalting4 := ⟨c3545M,
  GhostNGram.check_neverHalts c3545M c3545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3545t_closed)⟩
noncomputable def c3546M : Machine 4 := unpackMachine4 24577839457
noncomputable def c3546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330ffc0d00c0cfc03c43f2
noncomputable def c3546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3546t⟩
theorem c3546t_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546t.values = true := by
  decide +kernel
noncomputable def c3546 : VerifiedNonhalting4 := ⟨c3546M,
  GhostNGram.check_neverHalts c3546M c3546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3546t_closed)⟩
noncomputable def c3547M : Machine 4 := unpackMachine4 24705839457
noncomputable def c3547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0f0ffcd0fc8c3ffc340f1f034cfc00c03303ff3ccd
noncomputable def c3547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3547t⟩
theorem c3547t_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547t.values = true := by
  decide +kernel
noncomputable def c3547 : VerifiedNonhalting4 := ⟨c3547M,
  GhostNGram.check_neverHalts c3547M c3547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3547t_closed)⟩
noncomputable def c3548M : Machine 4 := unpackMachine4 24833839457
noncomputable def c3548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d0334ffc03c7c0d33c0ff000c0c303cc0cfc
noncomputable def c3548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f0cc83f20f37fcd00c8303
noncomputable def c3548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3548tl c3548tr
noncomputable def c3548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3548t⟩
theorem c3548tl_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tl.values = true := by
  decide +kernel
theorem c3548tr_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tr.values = true := by
  decide +kernel
theorem c3548t_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3548tl c3548tr (by decide +kernel) c3548tl_closed c3548tr_closed
noncomputable def c3548 : VerifiedNonhalting4 := ⟨c3548M,
  GhostNGram.check_neverHalts c3548M c3548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3548t_closed)⟩
noncomputable def c3549M : Machine 4 := unpackMachine4 24897839457
noncomputable def c3549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f0c0c3f2000c3c3f337c0dfc34ffc00c0cfc03c7fcd
noncomputable def c3549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3549t⟩
theorem c3549t_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549t.values = true := by
  decide +kernel
noncomputable def c3549 : VerifiedNonhalting4 := ⟨c3549M,
  GhostNGram.check_neverHalts c3549M c3549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3549t_closed)⟩
noncomputable def c3550M : Machine 4 := unpackMachine4 25025839457
noncomputable def c3550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330ffc0d00c0cfc03c43f2
noncomputable def c3550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3550t⟩
theorem c3550t_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550t.values = true := by
  decide +kernel
noncomputable def c3550 : VerifiedNonhalting4 := ⟨c3550M,
  GhostNGram.check_neverHalts c3550M c3550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3550t_closed)⟩
noncomputable def c3551M : Machine 4 := unpackMachine4 25089839457
noncomputable def c3551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fc33f0fcc3f203cc03ffc37c0d3c340f100c0cfc3034ccd
noncomputable def c3551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3551t⟩
theorem c3551t_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551t.values = true := by
  decide +kernel
noncomputable def c3551 : VerifiedNonhalting4 := ⟨c3551M,
  GhostNGram.check_neverHalts c3551M c3551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3551t_closed)⟩
noncomputable def c3552M : Machine 4 := unpackMachine4 25217839457
noncomputable def c3552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf3f0fccc3f03fffcdfc37ccd03c403033f0ffcf0343f2
noncomputable def c3552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3552t⟩
theorem c3552t_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552t.values = true := by
  decide +kernel
noncomputable def c3552 : VerifiedNonhalting4 := ⟨c3552M,
  GhostNGram.check_neverHalts c3552M c3552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3552t_closed)⟩
noncomputable def c3553M : Machine 4 := unpackMachine4 25345839457
noncomputable def c3553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f0fcbccdff343f3f0340f10fc4cfc00c03f03ff3f0d
noncomputable def c3553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3553t⟩
theorem c3553t_closed : every (GhostNGram.checkLocal c3553M c3553S 1) c3553t.values = true := by
  decide +kernel
noncomputable def c3553 : VerifiedNonhalting4 := ⟨c3553M,
  GhostNGram.check_neverHalts c3553M c3553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3553t_closed)⟩
noncomputable def c3554M : Machine 4 := unpackMachine4 25409839457
noncomputable def c3554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0fcffcd0fc8c3ffc343f1f034ffc00c0cfc03c7ccd
noncomputable def c3554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3554t⟩
theorem c3554t_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554t.values = true := by
  decide +kernel
noncomputable def c3554 : VerifiedNonhalting4 := ⟨c3554M,
  GhostNGram.check_neverHalts c3554M c3554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3554t_closed)⟩
noncomputable def c3555M : Machine 4 := unpackMachine4 25473839457
noncomputable def c3555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3f3ff343f230ffc0dfc34ffc00c0cfc03c7ccd
noncomputable def c3555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3555t⟩
theorem c3555t_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555t.values = true := by
  decide +kernel
noncomputable def c3555 : VerifiedNonhalting4 := ⟨c3555M,
  GhostNGram.check_neverHalts c3555M c3555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3555t_closed)⟩
noncomputable def c3556M : Machine 4 := unpackMachine4 25537839457
noncomputable def c3556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3f3ff343f230ffc0dfc34ffc00c0cfc03c7ccd
noncomputable def c3556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3556t⟩
theorem c3556t_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556t.values = true := by
  decide +kernel
noncomputable def c3556 : VerifiedNonhalting4 := ⟨c3556M,
  GhostNGram.check_neverHalts c3556M c3556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3556t_closed)⟩
noncomputable def c3557M : Machine 4 := unpackMachine4 3854655457
noncomputable def c3557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1f0f7cfcf0c40f130f3c3c00c0c30f0c0cfc
noncomputable def c3557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec03cff2ffc8cce00c83f2c3f4cfdf3f73f2
noncomputable def c3557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3557tl c3557tr
noncomputable def c3557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3557t⟩
theorem c3557tl_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557tl.values = true := by
  decide +kernel
theorem c3557tr_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557tr.values = true := by
  decide +kernel
theorem c3557t_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3557tl c3557tr (by decide +kernel) c3557tl_closed c3557tr_closed
noncomputable def c3557 : VerifiedNonhalting4 := ⟨c3557M,
  GhostNGram.check_neverHalts c3557M c3557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3557t_closed)⟩
noncomputable def c3558M : Machine 4 := unpackMachine4 16654655457
noncomputable def c3558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c3558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc8ccef33b3f2f3f4c320fc8ff2
noncomputable def c3558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3558tl c3558tr
noncomputable def c3558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3558t⟩
theorem c3558tl_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558tl.values = true := by
  decide +kernel
theorem c3558tr_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558tr.values = true := by
  decide +kernel
theorem c3558t_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3558tl c3558tr (by decide +kernel) c3558tl_closed c3558tr_closed
noncomputable def c3558 : VerifiedNonhalting4 := ⟨c3558M,
  GhostNGram.check_neverHalts c3558M c3558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3558t_closed)⟩
noncomputable def c3559M : Machine 4 := unpackMachine4 1310655457
noncomputable def c3559tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3be59be6ec16f966f9bb03be45be6ec16f916f9bb000285be6ec000380037943be40016ec0ef8800048c00000000600ef580001805bd60001e516f90005bb0
noncomputable def c3559tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1de02df325eb780b7cc90000000ca04077800058d01de000e2b56f5df377e47c520000a04003df377e43bd602ddf916f580b77e43bd77cddf91eb78000281
noncomputable def c3559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2792332208) c3559tll c3559tlr
noncomputable def c3559trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bd600158f96f5800563e00000194e0800066f93823be20015899eb796f95dd01df9be5775eb780055dd7adf7cdf3240005f37cd101de5be5775eb7e6f95dd
noncomputable def c3559trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1eb7df2c92f01de02b251c07780ac92f7ade02b24bc077df2c92f3bd79be58f96f5e6f963e3bd65be58f96f596f963e000f9be58f80005f2ca1f
noncomputable def c3559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 963614270) c3559trl c3559trr
noncomputable def c3559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32177880265) c3559tl c3559tr
noncomputable def c3559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be4b7cdf37016e00140018000), (unpackWindows 7 3 5 0x77c5eb780ef5bd677ac0038000), c3559t⟩
theorem c3559tll_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tll.values = true := by
  decide +kernel
theorem c3559tlr_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tlr.values = true := by
  decide +kernel
theorem c3559tl_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2792332208) c3559tll c3559tlr (by decide +kernel) c3559tll_closed c3559tlr_closed
theorem c3559trl_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559trl.values = true := by
  decide +kernel
theorem c3559trr_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559trr.values = true := by
  decide +kernel
theorem c3559tr_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 963614270) c3559trl c3559trr (by decide +kernel) c3559trl_closed c3559trr_closed
theorem c3559t_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32177880265) c3559tl c3559tr (by decide +kernel) c3559tl_closed c3559tr_closed
noncomputable def c3559 : VerifiedNonhalting4 := ⟨c3559M,
  GhostNGram.check_neverHalts c3559M c3559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3559t_closed)⟩
noncomputable def c3560M : Machine 4 := unpackMachine4 2590655457
noncomputable def c3560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c3560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff33830f3c3fff2f3f43f23fc8cce
noncomputable def c3560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3560tl c3560tr
noncomputable def c3560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3560t⟩
theorem c3560tl_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560tl.values = true := by
  decide +kernel
theorem c3560tr_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560tr.values = true := by
  decide +kernel
theorem c3560t_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3560tl c3560tr (by decide +kernel) c3560tl_closed c3560tr_closed
noncomputable def c3560 : VerifiedNonhalting4 := ⟨c3560M,
  GhostNGram.check_neverHalts c3560M c3560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3560t_closed)⟩
noncomputable def c3561M : Machine 4 := unpackMachine4 3870655457
noncomputable def c3561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd03c70f1f0f4cfcf3f0c3c00c3c30f0f3c31
noncomputable def c3561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fcce0c3f30f3fcbff2c3c83f2cfc8cce
noncomputable def c3561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3561tl c3561tr
noncomputable def c3561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3561t⟩
theorem c3561tl_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561tl.values = true := by
  decide +kernel
theorem c3561tr_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561tr.values = true := by
  decide +kernel
theorem c3561t_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3561tl c3561tr (by decide +kernel) c3561tl_closed c3561tr_closed
noncomputable def c3561 : VerifiedNonhalting4 := ⟨c3561M,
  GhostNGram.check_neverHalts c3561M c3561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3561t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
