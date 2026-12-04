import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part154
noncomputable def c883M : Machine 4 := unpackMachine4 2348644777
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8cf2f3c83f13ff00f1f0c83fcc3f0cfc30f00300fc303c03f33fc
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fffe0fcfccf0ff8cfef3fbc3effc8c3e03f8ffe
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 2412644777
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf20fc4ffc03c7c320ff30fc33f0c3c00c303c03f33fc
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fffe0fcfccf0ff8cfef3fbc3effc8c3e03f8ffe
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 2604692777
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d3cf00f1c034f3000c0c300cc0c3c
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3cf80fe333fcf2c337c32fcc8c3e
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 2604772777
noncomputable def c886tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78013ee87e5b3edeb13396cfb7ac46c56004fba0002cfb748c000000006000004fb7180000a00012300f6cfb7ac4
noncomputable def c886tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ae20000e08000027dbbd03da0000e09ed8827dbad0001db8ca062bd000099d03f400026772d8827dbad
noncomputable def c886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c886tll c886tlr
noncomputable def c886trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfccfb76d67e73dbd72db39cf6f5cb66c560002338007f6f5cb60001dba5e5800780006a6001f3edda980fcf6f5cb6
noncomputable def c886trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c56001f51f2d880135f6001e001f4df396827d8dece733eddb580f6827d8de7e5a09f6379ed880135f6
noncomputable def c886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2172397516502) c886trl c886trr
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38806) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4fb3edc0098000), (unpackWindows 11 3 5 0x19ce5f9c81f9cb62f6c4007e72d7e5a07b5b158000), c886t⟩
theorem c886tll_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tll.values = true := by
  decide +kernel
theorem c886tlr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tlr.values = true := by
  decide +kernel
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c886tll c886tlr (by decide +kernel) c886tll_closed c886tlr_closed
theorem c886trl_closed : every (GhostNGram.checkLocal c886M c886S 2) c886trl.values = true := by
  decide +kernel
theorem c886trr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886trr.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2172397516502) c886trl c886trr (by decide +kernel) c886trl_closed c886trr_closed
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 2) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38806) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 5548644777
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c4cf1f3c7c3c00c303030f00f1
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333ccfef0f80fec3fbcfe
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 6188644777
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1f0cb3f1c3c43f13fc4cfcf3f30f000c00f030f00f1
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0333ffbffec03fcfe0ffb0fef0f80fe33fb3fe
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 7788644777
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ff00f1f0c8f3c00c0c3c0cf00fc
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03f83c3333cc3ef3c83f2ffc8f3e
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 7916644777
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbcf2fcc80f2ffcbf3c03c433c00c0c3c3cf3c32
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf0f0cccff33c3fe3ff8cfefcf80fef3fbffe
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 7980644777
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203c7c32fcc833c00c033030f0f3c
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3c0feffc8c3e3cf83c3
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 8108644777
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc80f1f0c833c00c033030f0f3c
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3c3333cf3ef3cbff230f80fe
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 8236644777
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f0c8332fcc8f3c00c0c3c0cf00f1
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3c3333c0feffc8c3e3cf80c3
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 8300644777
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0cbf3203c8f3c00c0c3c0cf00f1
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3c3333c00330f8f3e03f8303
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 8428644777
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3e03cbc32fccbcf23ff3f3c33f033c00c0c3c3cf00f1
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffff83f3f33fcfe0ff80fe3cfbf3e33f8ffe
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 8556644777
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc8c3efcc80f2f3cbf3c03c433c00c0c3c3cf3c32
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf0fccccff33fcfe3ff80fe3cfbf3e33fbffe
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 8620644777
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333cf3effc8c3e03f80f2f0cbf323cf003030f033c03c7cf2
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 8748644777
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff203cbcf2f0c80f10fc7f3233f0f3cfcf0c3c00c03f00cf0ffc
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffe0fcfccf0ff8cfef3fbf3ef0f8f3e03f8ffe
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 8812644777
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff2fcc83f1f0c80f23ff3f3c33f033c00c0c3c3cf00f1
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffe0fcfccf0ff8cfef3fbf3ef0f8f3e03f8ffe
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 8876644777
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc32fcc8f3c00c0c3c0cf00f1
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333cf3e0fcbff230f80fe
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 8940644777
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333cf3effc8c3e03f80f2f0cbf323cf003030f033c03c7cf2
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 9004652777
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc34f0d0fc4ff1ffc4cfcf3f30f000c00f030f00f1
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c3fe3ffbffe03f8cfef0c8c3ef0fbcfe
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 9004692777
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f80fefcc830df0c8f3c00c0c3c03c7cf2
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 10668644777
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8332fcc8cf23cf00f100c033030f3c32
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030cccf0f3cf3effc8c3e0cf80fe
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 11308644777
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f8ff2ffc8cf20ccbf32f3c83f13ff00f13cf00300fc0c3c33f3c32
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fffe03cfccf0ff8cfef3fbf3e0cf8f3e03f8ffe
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 11372644777
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e3fcbff233c8332fccbcf20fc4ffc03c4f3c00c0c3c33f3c32
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fffe03cfccf0ff8cfef3fbf3e0cf8f3e03f8ffe
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 11948644777
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf03f8c3e3cf8003f3cbc32fcc8f3c00c0c3c03c7ff2
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 12588644777
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfbc3e3cfbff2fccbcf230f83f13ff00f13cf003003c0c3c33f3c32
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0f0c3cf0f333cc0f00cc00f3ff8cfef3f83fefffbc0f
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 12652644777
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf03f8c3e3cf8033f3cbc32fcc8f3c00c0c3c03c7ff2
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 15404692777
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e03fbc0d00c0c3c03c7c32
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 15404716777
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337c32f3c7c0d3337c3103c4c3c00c3c30f0f0cf1
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc33f3cfff3ff3f8c3ff0f80fe33fbc3f
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 15404772777
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbc3df0cbcfc00c0c3c33f00f1
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fe03f8cfef3f8ffe
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 18348644777
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00ccfef3fbc3ff0fbc3230fbc3c00c0c3c03c40fe
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 18988644777
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfef0c8c3ef0fbcfc00c0c3c33f00f1
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 20588644777
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c333fc3f230f80fe0ff00f100c0c3c03f3c32
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 20716644777
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c7c320fc8ffc00c0c3c0ff3ffc
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff83c333fc3fe03f8cfef3f8ffe
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 20780644777
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8c3e03c43f1f0c83fc3ff0c3c00c03f033f3ffc
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cff0ffc3c303fccff0ff8ffe03f8cfef3fbffe
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 20908644777
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc80f1f0c8f3c00c033030f03fc
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333fcf3e0fcbff230f80fe
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 21036644777
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0c8332fcc83fc00c0c3c3cf00f1
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333fc0feffc8c3e3cf80c3
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 21100644777
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0cbf32f3c83fc00c0c3c3cf00f1
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333fc00330f8f3e03f8303
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 21228644777
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f1f0c83f20ff0ffc00c0c3c33f3ffc
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff83f333fc3fe03f8cfef3f8ffe
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 21356644777
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c7c320fc8ffc00c0c3c0ff3ffc
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff83f333fc3fe03f8cfef3f8ffe
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 21420644777
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3e03f83f303c7c3200c0c3c0ff03f2
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 21548644777
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fcbffc03c43f133f03fc00c03f030f0ffc
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe0fcccfff3f83fef0f80fe33f8ffe
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 21612644777
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f10fc7c320ff0ffc00c0c3c33f3ffc
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe0fcccfff3f83fef0f80fe33f8ffe
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 21676644777
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03f83f303c7c3200c0c3c0ff03f2
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 21740644777
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03f83f303c7c3200c0c3c0ff03f2
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 21804692777
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03f8cff30fbcf2ffc8f3ef0c80f10f34c3c00c03303cf3f32
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 21804772777
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x19aa5a59fb8800038200000025a5aeb780f9aed000003e6ad5ab780f9aed03560000e0800000032816dd67cd66f2f759f359bc000a7cd5230000000018000007cd4600002800048c03567cd66f000066a3281
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5bf6001f31eeb78007de6001a001f2bef7580f97d6035603e5f59b7580f97d66ade001f799b7b9f355cebdef9aceeb80db9f355ce036f9aceeb800680005a6001a7cd5698006e6b3bae6def9aceebaf7b9f355ce
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1579876878494) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f27cd40038000), (unpackWindows 11 3 5 0xb7eef7bb6f7036f75bdab7800dbdd6dbac0d58000), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 2) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1579876878494) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 23084644777
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ffbcfe0ffbffe03f8c3ef0f80f100c0c3cf0c8cfe
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 24748644777
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc0fe30f8f3e0f0fcf2f0cbf323cf00300cc0c3c03c7ff2
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 25388644777
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03f83f1f0c8c3e33f0ffc00c03f030f00f1
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff83f3f3f83fe3ff8cff
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 25452644777
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3230fbc3e3ff00f100c0c3c33f03f1
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff83f3f3f83fe3ff8cff
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 2604852777
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0f10ccf3333c300c733300c0f00330000c330300ccc3303c
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330f333f8300fcc03c00fe303f80ccd333c4c0cd333340cfe
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 2) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 2605028777
noncomputable def c935tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc30f3c3c33f00f000c303030c30f0
noncomputable def c935tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dcfc4ff1ffc7cf103c70f133c43f1
noncomputable def c935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c935tll c935tlr
noncomputable def c935trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe3c0bf0203f8302c334c02f00b302
noncomputable def c935trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333cffef3f83fecffbffe
noncomputable def c935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c935trl c935trr
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c935t⟩
theorem c935tll_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tll.values = true := by
  decide +kernel
theorem c935tlr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tlr.values = true := by
  decide +kernel
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c935tll c935tlr (by decide +kernel) c935tll_closed c935tlr_closed
theorem c935trl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935trl.values = true := by
  decide +kernel
theorem c935trr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935trr.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c935trl c935trr (by decide +kernel) c935trl_closed c935trr_closed
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 2605188777
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c0f3c08302cc080fe03340f1c3c4c3c00c0c30c0c70cd
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 2605828777
noncomputable def c937tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f0cfcc330f0cf3c00330000c33030cf0c33330
noncomputable def c937tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c330f03c3ccf0f3303c000f0c03c0c0f00c3c
noncomputable def c937tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c937tlll c937tllr
noncomputable def c937tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc031cf3f333fccfff33f3c0ccf3333c0fcf330fc
noncomputable def c937tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d333c4c3f133fc4c0f130cc4cf31003c40cf1
noncomputable def c937tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c937tlrl c937tlrr
noncomputable def c937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c937tll c937tlr
noncomputable def c937trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0233f343002cc008cccd30c34cf0d30334c3cd
noncomputable def c937trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc20c30b30c20330b3f020cc0b33020fc0800c2
noncomputable def c937trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c937trll c937trlr
noncomputable def c937trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f33ff8300fcc03cccfe003f8c0fe033f8c3fe
noncomputable def c937trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f3ccfccf3f3f0f0cc3f330f0fc3f30cf
noncomputable def c937trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211983) c937trrl c937trrr
noncomputable def c937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c937trl c937trr
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c937t⟩
theorem c937tlll_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tlll.values = true := by
  decide +kernel
theorem c937tllr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tllr.values = true := by
  decide +kernel
theorem c937tll_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c937tlll c937tllr (by decide +kernel) c937tlll_closed c937tllr_closed
theorem c937tlrl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tlrl.values = true := by
  decide +kernel
theorem c937tlrr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tlrr.values = true := by
  decide +kernel
theorem c937tlr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c937tlrl c937tlrr (by decide +kernel) c937tlrl_closed c937tlrr_closed
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c937tll c937tlr (by decide +kernel) c937tll_closed c937tlr_closed
theorem c937trll_closed : every (GhostNGram.checkLocal c937M c937S 2) c937trll.values = true := by
  decide +kernel
theorem c937trlr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937trlr.values = true := by
  decide +kernel
theorem c937trl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c937trll c937trlr (by decide +kernel) c937trll_closed c937trlr_closed
theorem c937trrl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937trrl.values = true := by
  decide +kernel
theorem c937trrr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937trrr.values = true := by
  decide +kernel
theorem c937trr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211983) c937trrl c937trrr (by decide +kernel) c937trrl_closed c937trrr_closed
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c937trl c937trr (by decide +kernel) c937trl_closed c937trr_closed
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 2) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 2605988777
noncomputable def c938tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f300ccc333300fcc03c30000c03030cc0c33c30
noncomputable def c938tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c40031300c4303ccf3c333f0cffc03c3c
noncomputable def c938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c938tll c938tlr
noncomputable def c938trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd033340c0d30cc4cf31003c400cd
noncomputable def c938trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c00fe0c03c330233f34000200c083f02
noncomputable def c938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c938trl c938trr
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c938t⟩
theorem c938tll_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tll.values = true := by
  decide +kernel
theorem c938tlr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tlr.values = true := by
  decide +kernel
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c938tll c938tlr (by decide +kernel) c938tll_closed c938tlr_closed
theorem c938trl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trl.values = true := by
  decide +kernel
theorem c938trr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trr.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c938trl c938trr (by decide +kernel) c938trl_closed c938trr_closed
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 2) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 2606788777
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf1f0f303100c0c3030f00f1
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfef3f8c0ffcc80fe0ccb3323ccb0fe
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 2607428777
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1303343ffc300c400f10c0f00cfc000c3303003fc033fc
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c0ffe0c03c33cf0fcc803f230f34cfcd0ccc800fe
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 2) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 2607588777
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c0cd003c4c0f1033c4333ccccf0303c000c33030cc0f0c031
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330f333f8300fcc03c00fe303f83332333340332cccc80cfe
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 2) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 2607748777
noncomputable def c942tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc30f0f3c33f0cf000c0c303cc0ff0
noncomputable def c942tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdcc340cdc3373f1ccc40f1c3c700d
noncomputable def c942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c942tll c942tlr
noncomputable def c942trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c8cf20fc8f3230c8332ccc80f2
noncomputable def c942trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333f3fe03fb0fe0ff8c0f
noncomputable def c942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c942trl c942trr
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c942t⟩
theorem c942tll_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tll.values = true := by
  decide +kernel
theorem c942tlr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tlr.values = true := by
  decide +kernel
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c942tll c942tlr (by decide +kernel) c942tll_closed c942tlr_closed
theorem c942trl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942trl.values = true := by
  decide +kernel
theorem c942trr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942trr.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c942trl c942trr (by decide +kernel) c942trl_closed c942trr_closed
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 3116876777
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c0c3e003f83303300c400f1000c330300c0f0c0cd
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 2) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 3756876777
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfe003c4c0f130337303c000c330300c0f0c031
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f300f0cc3f3333033f8ccfe0cccc300f
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 2) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 2988908777
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03303c0fec3f4c3ec3f80f1c3c4c3c00c0c30c0c40fd
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 2604932777
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c433fc0fff0c03103fc03ff0000c330300cfc0303c
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf03ff8300f0cf3ccffd303f4c3fd03ff400fe
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 2) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 2) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 2) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 2605428777
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c0f3f083c2cf080fe03f40f1c3c4c3c00c0c30c0c70fd
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 2606388777
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f400f100fc430fc000c330300c0f0c031
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c030f03c3c03fe0c30833c2003f8300f
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 2) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 2607028777
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40fdc3f703100c0c3030f00f1
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfe303f0fe3fcbff203f8cfe
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 2796956777
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0cc0f0f0c0fec3fb3c303f40f1c3c4c3c00c0c30c0c70fd
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 3116956777
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c0f3e003f833c3300c400f1000c330300c0f0c0fd
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 2) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 3436956777
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec3c40fdc3f703100c0c3030f00f1
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff3303f3f333fbcfe0fccff3
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 3756956777
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0cf3c00fe03ff833f3300c400f1000c330300c0f0c0fd
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 3885172777
noncomputable def c954tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccf0f33cfc0f0303c3c0f0333c30cc00330c0cc3c030000c0c0300c0c3c330
noncomputable def c954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c4fcf1f33c70cf1333c43cf1fc3c730f13c3c700f1c00c400f10c3c40cf1
noncomputable def c954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c954tll c954tlr
noncomputable def c954trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f80cfecc3fb00fe0c3f8f0fef030bc0023030b00cdc003400cd3000800fe
noncomputable def c954trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3c330f3c03ff00fccc3cfcfeff3f83cfe333fbccfecf3f8300f
noncomputable def c954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199934) c954trl c954trr
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c954t⟩
theorem c954tll_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tll.values = true := by
  decide +kernel
theorem c954tlr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tlr.values = true := by
  decide +kernel
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c954tll c954tlr (by decide +kernel) c954tll_closed c954tlr_closed
theorem c954trl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trl.values = true := by
  decide +kernel
theorem c954trr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trr.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199934) c954trl c954trr (by decide +kernel) c954trl_closed c954trr_closed
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 3885188777
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03fb0fecc0b0020c08f0203340f1c3c4c3c00c0c3000c70cd
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 3885252777
noncomputable def c956tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff0303c0cff333fcc0fc0c3f0000c0303000fc3c3f0
noncomputable def c956tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc7cff10ffc73ff103fc70ff1c00c400f1c03c4cff1
noncomputable def c956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c956tll c956tlr
noncomputable def c956trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffbc0fe03ffb0ffe003fb00fe003f700fd30008c0fe
noncomputable def c956trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfffff8300f0fffb3ffe3fffb300f
noncomputable def c956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249854) c956trl c956trr
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c956t⟩
theorem c956tll_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tll.values = true := by
  decide +kernel
theorem c956tlr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tlr.values = true := by
  decide +kernel
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c956tll c956tlr (by decide +kernel) c956tll_closed c956tlr_closed
theorem c956trl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trl.values = true := by
  decide +kernel
theorem c956trr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trr.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249854) c956trl c956trr (by decide +kernel) c956trl_closed c956trr_closed
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 3885268777
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03fb0fecf0b0020f08fc203f40f1c3c4c3c00c0c3000c70fd
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 4269444777
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c003303ccfe03fb0fef3fbcf1c3c4cf1f0f0030c0c0c3c03c7002
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 4909444777
noncomputable def c959tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f30fc33f0c3c00c00f0c3c00fc
noncomputable def c959tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0b0020f08ff1c3c43f1cfc7ff1
noncomputable def c959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c959tll c959tlr
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333cc0f00ccc33033cffe0ffb3fe03fbfc200fb03ec3fbffe
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c959t⟩
theorem c959tll_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tll.values = true := by
  decide +kernel
theorem c959tlr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tlr.values = true := by
  decide +kernel
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c959tll c959tlr (by decide +kernel) c959tll_closed c959tlr_closed
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 3885772777
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3c0cf0f3000c0c300cc003c
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0fe303c0c20337002cc0b0c2
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 3885812777
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fc30b002cc080fe03c4c3c3cf033000c0c303cc00cd
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 3885828777
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fc308302cc080fe0334f3c03c4f3000c0c3030f3002
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 3885892777
noncomputable def c963tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7b235bd6ea00078006bb07b232bd6ea1ec88012ba88aa32bd6ea22a8d6f5ba8000b5bd52300029af548c000b2bd523000056f5180000000006000001af5180000a00012322a88012ba8
noncomputable def c963tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf6000030200000025e599155eb7ac503d8095eb155155eb7ac503d97adeb140005eb7abd5454095eb140005ea3281001f5bd6ec000000032810000035eaf59150257ac5
noncomputable def c963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2091867056) c963tll c963tlr
noncomputable def c963trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x19155eb78d603d97ade3580f602578d65454095e35991502578d654557ade35951500d78d66454035e359515000094a54540002469915000091a645400025280f600d78d6
noncomputable def c963trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22a8d6f555f7b235bd557e2a8caf555f8aa26bd557dec89af555f7b232bd557dec8800655f8aa2004957c007d6f5627001e6bd589c007caf56278aa2001957dec8801255f
noncomputable def c963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013267495) c963trl c963trr
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99260310) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5eb704ae035eb7acaf535ea00480030000), (unpackWindows 7 3 5 0xf6462a8800f03d8c8a95150000), c963t⟩
theorem c963tll_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tll.values = true := by
  decide +kernel
theorem c963tlr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tlr.values = true := by
  decide +kernel
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2091867056) c963tll c963tlr (by decide +kernel) c963tll_closed c963tlr_closed
theorem c963trl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963trl.values = true := by
  decide +kernel
theorem c963trr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963trr.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013267495) c963trl c963trr (by decide +kernel) c963trl_closed c963trr_closed
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99260310) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 3885908777
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0fe303c3c2cc0b0c2cf080fd3cf00f13cc003030c033030f3002
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 3885972777
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc433cffc0c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0fc30b3c203fb002cc083cd03c4ccd3f340c2
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 3886060777
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3f7fff10c3f73ff103fc43ff13ffc73031fcff030310cff000303c0c0303c3cff000f1
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3c33cf3cf3c300f3fffbfffecc03c3ffef03f80ffe003f8c3fdf0ff4c002303fb3ffe
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 3886076777
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f00203f8c0f30c40f100c3c3030f0cfd
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 4270244777
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f3c0cc0f300f0c203f8303cc080f1c008c3c00c003c3cf00c2
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 4910244777
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf080fc23000800f100fc403c20f3f0c0fc0c3f0303c000c00cf0003f0cffc
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33c300fccfcf3ff303c3c3033cc0cc00fe300f8cf3e00ff80f33
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 3886612777
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c0cd0ccf3333c003c733300c0f00330000c330300ccc3303c
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330f333f8300fcc03c00fe303f8c0f233334c032333c80cfe
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 3886692777
noncomputable def c971tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ec8cef5ba88aa35bd6ea1ec88073ba8000b5bd52322a88073ba88aa33bd6ea000056f5180000a0001231ec38000180000000006022a3800018000013bd4600002cef548c
noncomputable def c971tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x545439deb159150e77ac503d8000e6740000e77abd00017adeaf40005ea32815454000e674007d6f5bb0001e01ceec0007cef5bb00000000ca05915000399d
noncomputable def c971tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2115496795048) c971tll c971tlr
noncomputable def c971trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x645439de3580f60e778d65454000e33991500038ce545439de3580f6000038200000025e580f65eb7ac554557adeb159155eb7ac554540000e080005ea9796
noncomputable def c971trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8aa35bd557dec8d6f555f7b2201cd57e2a8cef555f7b233bd557c007cef5627001f5bd589e2a8800050f64557ade3580f65eb78d6001e000189e2a8807355f
noncomputable def c971tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448845474006) c971trl c971trr
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66050292421) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17adc73bd6f59dea01cc0018000), (unpackWindows 7 3 5 0xf6462a8800f03d8c8a95150000), c971t⟩
theorem c971tll_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tll.values = true := by
  decide +kernel
theorem c971tlr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tlr.values = true := by
  decide +kernel
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2115496795048) c971tll c971tlr (by decide +kernel) c971tll_closed c971tlr_closed
theorem c971trl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971trl.values = true := by
  decide +kernel
theorem c971trr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971trr.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448845474006) c971trl c971trr (by decide +kernel) c971trl_closed c971trr_closed
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 2) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66050292421) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 3886772777
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x47601b9576b1d806e55d8b0e000dc562c380002810000000ca072ca80039b90022372afb0116006eb9cac5801bae70002800048c000000006018728000180656600012319588dcabec
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc8dca65f6572372997c0088000627cb2ae55f31b2ca80098ce6562000189c0088dd7db26562375f6c8196006eaaaac580000e080000009896ae5801baaa80003957cc6
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74625057666) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xdc37280018000), (unpackWindows 11 3 5 0xcae400ce59565620046b96032cac5808b22c38000), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74625057666) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 3886796777
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4c0d3334c3100c3c3030f00f1
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cc0f0c3c00f03c80fec3fb00f
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 3886860777
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff430fdcc3f4fff10ffc73ff1fffc400f1fcff330310cff000303c0c0303c3cff00ff1
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cf0cf3cf3cf0c03cfffeffffb300f0fffbc0fe03ff800fef0ff4c032303fb3ffe
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 3886876777
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f0fec0c80fe303c0f1c3c4c3c00c3c3030c4cfd
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 3887380777
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8c0f03343cdc0c803103c4cf000c0c3030f000d
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 3887388777
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03203f80f100c0cf030f03cd
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 3887412777
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f03f8c0fc3cb032cccb3f203c4c3c3cf0cf000c03303fc03cd
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 3887420777
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3cdc0c80fe30f033100c0cf03fc00f1
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 3887460777
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f03203f8ffdf3f43fdfff7c3df0c40f1f3c0030f0c0cf030f0cfd
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 3887468777
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f33fb03203fbcfe3ff40f10ff7cf000c0cf030f3ffd
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 3887500777
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3fdfffc403fdcffc40ff10ffc4fff1fcff033fc3cff330f0000c030f00c0f000f1
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cfcc03ffffe0c03c33cfcfff80ffe0fff8c0fe300c800fef03f8fffe
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 2) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 3887508777
noncomputable def c983tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3d9bcf6f319366f3dbcc0001dbf6ef00f676fdbcc64d9dbf6f30002f6e748c000bbc9d2300006f271800000000060000076e7180000a00012300078007db0
noncomputable def c983tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x173a5e5800064e979600017edce080001f7938200000025e5800000fbcbd03d80000e0800064e32810000000ca040005ce328164e003ef2b60ba0000382
noncomputable def c983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2681536019920) c983tll c983tlr
noncomputable def c983trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x64e0001d7b99365fb79f69b279edfac9ec99f79ec29b267de7b0a6c9dfb7eb2001f9edfac8007dfb7eb203d99ede6780f61f7999e7b277edfac9ec9e7b7eb2
noncomputable def c983trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ec980fb8679b2603ee19e6c9f6fd65f7b27bcf597e6c9ef3d65f001fdb9d89c007ef2762764d87de67da7058000a1f001e000189dec9f6fd65f
noncomputable def c983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732591188470) c983trl c983trr
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66135488926) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x379ef6fd01f67de73dbdfb7de4fdb9c0038000), (unpackWindows 8 3 5 0x9b26f64d938000f64d807b27058000), c983t⟩
theorem c983tll_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tll.values = true := by
  decide +kernel
theorem c983tlr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tlr.values = true := by
  decide +kernel
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2681536019920) c983tll c983tlr (by decide +kernel) c983tll_closed c983tlr_closed
theorem c983trl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trl.values = true := by
  decide +kernel
theorem c983trr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trr.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732591188470) c983trl c983trr (by decide +kernel) c983trl_closed c983trr_closed
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 2) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66135488926) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 4271844777
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc80f1c0c833c00c033030f0f3c
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cfc3303ccc3c3cb3f203f83c3
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 4911844777
noncomputable def c985tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c90c50150d7000095d3184ce0002576c000000003140400055c724b0c0000000000c0000005c7243000001400002c30000000785744
noncomputable def c985tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6184c02577ce8044e8571db265184c02577ce9435c0000131e0000078571c0800000002d11600000724b445984ce00001b26
noncomputable def c985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4733053961986) c985tll c985tlr
noncomputable def c985trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1100000e2f4ce6c0000240c00008571c90344e6c7857507d86180095d37e6d43402577dc9b5180095d37e5186002574df8d71300000903
noncomputable def c985trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6d4340007721d461300024e5f6184c0009397d46182577d84f39b5095df60dc00110001e13b6d46095df613d86182577d84f
noncomputable def c985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 74565439023) c985trl c985trr
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 253798215339358) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x78478570095d71c90002615c70001c0000), (unpackWindows 13 3 6 0x1435c44e6d861851861b51839b5186135184c001161338044e6d4340000), c985t⟩
theorem c985tll_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tll.values = true := by
  decide +kernel
theorem c985tlr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tlr.values = true := by
  decide +kernel
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4733053961986) c985tll c985tlr (by decide +kernel) c985tll_closed c985tlr_closed
theorem c985trl_closed : every (GhostNGram.checkLocal c985M c985S 2) c985trl.values = true := by
  decide +kernel
theorem c985trr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985trr.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 74565439023) c985trl c985trr (by decide +kernel) c985trl_closed c985trr_closed
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 2) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 253798215339358) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 5292852777
noncomputable def c986tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccf0f33cfc0f0303c3c0f0333c30cc00330c0cc3c030000c0c0300c0c3c330
noncomputable def c986tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c4fcf1f33c70cf1333c43cf1fc3c730f13c3c700f1c00c400f10c3c40cf1
noncomputable def c986tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c986tll c986tlr
noncomputable def c986trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33f83cfec33fbf0fe033f8ccfecc3fb00fe0c3fb00cdc003400cd003f8f0fe
noncomputable def c986trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3c330f3c03ff00fccc3cc0c3f030cc0033f3fbfcfef000c300f
noncomputable def c986tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212222) c986trl c986trr
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c986t⟩
theorem c986tll_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tll.values = true := by
  decide +kernel
theorem c986tlr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tlr.values = true := by
  decide +kernel
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c986tll c986tlr (by decide +kernel) c986tll_closed c986tlr_closed
theorem c986trl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986trl.values = true := by
  decide +kernel
theorem c986trr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986trr.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212222) c986trl c986trr (by decide +kernel) c986trl_closed c986trr_closed
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 2) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part154
