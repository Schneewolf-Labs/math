import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c660M : Machine 4 := unpackMachine4 16228647277
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c2fc00803c2f000833f130008f002fc0c433cc3c0c4f00c000c3300cfc03000f1
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f3c0fff03f0c0fff03303ccf303fcc0cc0ffe0c0ccf0fe0c3fb30fefc3f8f033
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 2) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 16228647477
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfcf03ffc0fc0ffe3c3fbf0fe03ccc03c20cfc7f002fc0c40030fc0f033fc003c433c2
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 18756647457
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc033bf3c20033833c2c0f0bc3c2ccf0b00f1cc0c400f1f00f00030000f3003c0c0c403c2
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3ff3cfcff3f03cff33f3fcfcf0f3fffccfcf333fccc0f333c33bf0cec3ccc33f3
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 18759855217
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c200f0833c23cf0bc0f1000c30030003c7c00d
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3f03cfc3f3f3fcfcf3f3fc3380f330cfcff3f3
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 2) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 18772647237
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc4c0c3c300f1ccc30f000c30300cc33f0
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff30cfffce0ccccf3fc3bcce0f08fc2f0383ce
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 18772647337
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccf33fcffcefc3bcce0cccfc233083c23c300300030c0c03c7c0e
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 18772647377
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccf33fcffcefc3bcce0ccc00e0f08fc203c40303030f0c330bc0e
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 18772647457
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1330bcf103c4cf13fc4f3cf0c4c3c00c03300cf3f31
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc33fff3833333cfcce0f3bf0e3f0bc0e3338fce
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 18772647537
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c43f13308f3c00c03f030f00fc
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf33fcffcef03bf0ef338333
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 18772647577
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08cc20f08f3c00c033030f00f1
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf33fcffcefc380cef338333
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 18788647237
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf08f3c2fc3c7c0f13c3c403c2fc333f00c3c333c030000c30030f003000f1
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3fffcfc0f3f3cfcff3f30fcfff3fe03ccc33fe3c3fbf0fe3cff833f3
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259010) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259010) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 18788647277
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f3c0fff03f03cccf033fc0cc33f30cf0bf00200f0800f1000c3f00cf0008f0fe
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 18788647297
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cc03c20cf08f0fecc008f002000c3f00c003c7f002
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff303f3c0fff03f0cfcfc03f3c0cff03303ccc303f
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 18788647337
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc0f3f0cf08f0fe03ccff00c003c4300c000c0000c3c03003c2
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 18788647397
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f03cfc33f3fc0cc0f333c0fc03c20cf0800f1000c3f00cfc008f0fe
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 18788647457
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f303cfcf0fefc3f80f33003c403c2000c3f03cfc0c433c2
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 18788647477
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f03cfc33f3fc0cc0f333c0fc03c20cf0800f1000c3f03cfc008f0fe
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 18788647497
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f03cfc33f3fc0cc0f333c0fc03c20cf0800f1000c3f03cfc008f0fe
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 18788647537
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff3fffcfcff00ffc0fff3f0fc0cff3f03c000c00ff03c3f0f3fc
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc0f3f3fff80f330cfcc3fc23c3f833c203fc403c203f08f3fe
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 18788647577
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f3c3f80f330cfcc03c2000c3f03c003c433c2
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 18788647597
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0ff03cfcf0ff3c0fc0f330cfcff03f3c3f803c20cf0800f1000c3f03cfc00bf033
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 18804647237
noncomputable def c681tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cccf3300cc00c000cc0330cc
noncomputable def c681tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0bcc20f0b0f13f33fcc03c4cc2
noncomputable def c681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c681tll c681tlr
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffff3f3ccff30cfff33ccccf33fffbfc2f0fbcfe0ccccf3
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c681t⟩
theorem c681tll_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tll.values = true := by
  decide +kernel
theorem c681tlr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tlr.values = true := by
  decide +kernel
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c681tll c681tlr (by decide +kernel) c681tll_closed c681tlr_closed
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 18804647337
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccf33fcfffefcfbcfe0cccfc233083c23f300300c30ccc03c7c3e
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 18804647377
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc20fc4cc20f08fcc00c00f033300f1
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf33fcfffe0cfbf3ef3f8333
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 18804647537
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33080f10fc43fc00c03f033f0ffc
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf33fcfffe3f0bc3ef3f8333
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 18804647577
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf083f13308ffc00c03f033f00f1
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf33fcfffef0fbcfe0ff8333
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 25156647337
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c40cc0f300f1ccc30f000c30300cc33f0
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0f3833303ccc0e33083c23f08f0e
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 25156647537
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c40fc0ff00f1c3c03f000c3030ccc33f0
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3ce0ccc0f33f08c0e3fc4cc20f08f0e
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 25159847217
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc33f3c38fc23038333330b0f1cfc733100c303103c43c2
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 25188663217
noncomputable def c689tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x53140000a0531d80659d08c760196742d1d80659d08c760016742d1d80059d00000000060009d80059d04c76001674009d80659d0
noncomputable def c689tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb46c001553409b000554d4c6c001553631b000554d8d94000185536500036150000000ca06ca6000050d4d9400018563650003615
noncomputable def c689tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3068217262721) c689tlll c689tllr
noncomputable def c689tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8da202cedb631880b3b6db46202cedb536880b3b6d001202cedb409880b3b6d4c6c019553631b006554db46c019553531880b3b6d
noncomputable def c689tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d940015cc800000653020012019686aca6000572ab46232cedb53688cb3b6d026232cedb53188cb3b6d8c6232cedb63688cb3b6d
noncomputable def c689tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1221278573) c689tlrl c689tlrr
noncomputable def c689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41607910733) c689tll c689tlr
noncomputable def c689trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8da202d379a31880b4de6b46202d379936880b4de6001202d379809880b4de6b2a200168e93688005a3a8da200168e931880b4de6
noncomputable def c689trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26c02ba2ac0000ca648300005a6520c0000cb4ca7b46232d37993688cb4de6026232d37993188cb4de68c6232d379a3688cb4de6
noncomputable def c689trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1221283302) c689trll c689trlr
noncomputable def c689trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d9402d331d36500ae8b38d9402ba2cd36500b4cc74c6c5a662ae31b16998ab8c6c02ba2aed1b00ae8ab026c5a662aed1b16998ab
noncomputable def c689trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8da25a6636e31896998dbb4625a6636d36896998db00125a6636c09896998db4c6c02d331e31b00b4cc7b46c02d331d31896998db
noncomputable def c689trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41608236231) c689trrl c689trrr
noncomputable def c689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1312918530219) c689trl c689trr
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2432293689138) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x65a00b400ca00140018000), (unpackWindows 15 3 5 0x168da31b2636026d1b45368da318c6298c4098d94c8d949b280048000), c689t⟩
theorem c689tlll_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tlll.values = true := by
  decide +kernel
theorem c689tllr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tllr.values = true := by
  decide +kernel
theorem c689tll_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3068217262721) c689tlll c689tllr (by decide +kernel) c689tlll_closed c689tllr_closed
theorem c689tlrl_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tlrl.values = true := by
  decide +kernel
theorem c689tlrr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tlrr.values = true := by
  decide +kernel
theorem c689tlr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1221278573) c689tlrl c689tlrr (by decide +kernel) c689tlrl_closed c689tlrr_closed
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41607910733) c689tll c689tlr (by decide +kernel) c689tll_closed c689tlr_closed
theorem c689trll_closed : every (GhostNGram.checkLocal c689M c689S 2) c689trll.values = true := by
  decide +kernel
theorem c689trlr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689trlr.values = true := by
  decide +kernel
theorem c689trl_closed : every (GhostNGram.checkLocal c689M c689S 2) c689trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1221283302) c689trll c689trlr (by decide +kernel) c689trll_closed c689trlr_closed
theorem c689trrl_closed : every (GhostNGram.checkLocal c689M c689S 2) c689trrl.values = true := by
  decide +kernel
theorem c689trrr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689trrr.values = true := by
  decide +kernel
theorem c689trr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41608236231) c689trrl c689trrr (by decide +kernel) c689trrl_closed c689trrr_closed
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1312918530219) c689trl c689trr (by decide +kernel) c689trl_closed c689trr_closed
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 2) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2432293689138) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 25188703217
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf833303ccfc20308cc20f08c3e
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 25188711217
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f34c0203c4ccd0f37cf03fc3f3000c3c3033c3ff0
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f00cc33303ccc3e0cf83c23c08cc23f08f3e
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 25188719217
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc33303ccc3e0f08fc23cf8fcd03c4ccdf3c0030f0c3f30ffc0cc2
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 25188783217
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c43f133f7cf000c3c30fcc3ff0
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33303ccc3e33083c23f08f3e
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 2196647237
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x133747756a9001236c77840006ec32810271bab63c000000032814cdc000daa5337477650c9b94d8eeb600004776180000000006026e500001804cdc000143009c006d8f0
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1236f313c004d5bcc4f0267bb0dc5c004806599b0013619666c099eeade3a0000329920c000363bb2600000194c080005865302026601b78e80998003717
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1297817057) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6c771dda3bad5b11b63bab4036d86500cbbb0c0018000), (unpackWindows 4 3 5 0x26699b80048000), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1297817057) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 2228647237
noncomputable def c695tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1b58a70f6637cd5058a7140000cf2991b9db58f6637ca345136d60000002830025b58f6637ca0c29c50a00000350f0000000f6637c300714294000000283096d6280000003000000000000000c014294280000003004db58a0000000c00025b58000000a0c
noncomputable def c695tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x2400cf6638129c5130033d98e0496d62998df34f710096d60000033ca544db5800000cf299db58a6637cd3dc400000000000c5010000006637c3140400098000033d9909db58a0cf66371f1b58a7000cf6548c7144e00000cf6641c50a5000000cf29
noncomputable def c695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 679307434616478844) c695tll c695tlr
noncomputable def c695trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x96d98df0d6170000090000c56c6c000001f0c5189037144db0000cf916800000000c51890300025b000003585d629c5033d98df4e29c50a0000cf4148025b5a37cd3d02a0000008df0c5180800000033d98df266e76d68df34f40a800096c00033e45a
noncomputable def c695trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x90033e481bca7144c00cf9206f00025b7cd3d09d6c96e76df34f4275b9db9db7cd3d09d6ca7144c00033db430096e78df34f6d0c96e76d98df3563f58a7140033d04cadc5136c00000d63f9db9db6637cd58fdb9db9e37cd3db43
noncomputable def c695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2626308627227) c695trl c695trr
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 3229186) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 6 0xcf6633d98df0033d98df34f0000cf6637cd8df0c50000c56637c3000003000000), (unpackWindows 18 4 6 0x6e76e70096e76d629c9db9db25b9db7144db00025b6e76d65136d60096d658a71471429429c5139db58a25b58a29c50a000009000000), c695t⟩
theorem c695tll_closed : every (GhostNGram.checkLocal c695M c695S 3) c695tll.values = true := by
  decide +kernel
theorem c695tlr_closed : every (GhostNGram.checkLocal c695M c695S 3) c695tlr.values = true := by
  decide +kernel
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 3) c695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 679307434616478844) c695tll c695tlr (by decide +kernel) c695tll_closed c695tlr_closed
theorem c695trl_closed : every (GhostNGram.checkLocal c695M c695S 3) c695trl.values = true := by
  decide +kernel
theorem c695trr_closed : every (GhostNGram.checkLocal c695M c695S 3) c695trr.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 3) c695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2626308627227) c695trl c695trr (by decide +kernel) c695trl_closed c695trr_closed
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 3) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 3229186) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 2231847237
noncomputable def c696tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x6656540cd5e169d096546800cd5d28451a48a00000348d1951a48000334a5c0096540cd5e169d1a48a48000000a0c00965400000028309654280000003000000000000000c0122922800000030045950a0000000c01245950000000a0c
noncomputable def c696tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x51a49100335785e400000000031460225951a35785d3526565468d5e174d4900000900335785e5a48a4800000cd2900965400000334a400000000000c50100025e0000cd5e21a4917800033578800000035785d140524595000000cd29
noncomputable def c696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2694637467836207748) c696tll c696tlr
noncomputable def c696trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x25935785d505c00002400031591b000000003146240c000002174518903000259000003505da491640003362520096545e174d39a9469228000334e4a0000000cd5e17499951a48335785d460002590000cd8949995951785d34e6a
noncomputable def c696trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x9003362799d46924400cd89e6700025985d34e954c966566174d3a55395995985d34e954d46924400033593b0096655e174d64ec966564d5e17543765469200334e44ada4916400000d43795995935785d50dd995995785d3593b
noncomputable def c696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2574930499867) c696trl c696trr
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 101029332482) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0xcd5e135785d0033575e174d0000cd5e17450000c5000003000000), (unpackWindows 17 4 6 0x66566500966595951a25951a95995925995969245900025966565449165400965465469269229251a49151a48a000009000000), c696t⟩
theorem c696tll_closed : every (GhostNGram.checkLocal c696M c696S 3) c696tll.values = true := by
  decide +kernel
theorem c696tlr_closed : every (GhostNGram.checkLocal c696M c696S 3) c696tlr.values = true := by
  decide +kernel
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 3) c696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2694637467836207748) c696tll c696tlr (by decide +kernel) c696tll_closed c696tlr_closed
theorem c696trl_closed : every (GhostNGram.checkLocal c696M c696S 3) c696trl.values = true := by
  decide +kernel
theorem c696trr_closed : every (GhostNGram.checkLocal c696M c696S 3) c696trr.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 3) c696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2574930499867) c696trl c696trr (by decide +kernel) c696trl_closed c696trr_closed
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 3) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 101029332482) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 2187047257
noncomputable def c697tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030803c2fc3c400023030800f1c03c7c00c000c3c030c00c4f0f1
noncomputable def c697tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c00cf33ce3cf3bf3ce3033bc0ce30f0bc3c2c003833ce
noncomputable def c697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c697tll c697tlr
noncomputable def c697trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf330fccc0f33c3ccccf33cccccf3333c0cff0330cccff333
noncomputable def c697trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33cf3f3fcfcff00ffc3cc33f33fccfff333c3cf33f3
noncomputable def c697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c697trl c697trr
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c697t⟩
theorem c697tll_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tll.values = true := by
  decide +kernel
theorem c697tlr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tlr.values = true := by
  decide +kernel
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c697tll c697tlr (by decide +kernel) c697tll_closed c697tlr_closed
theorem c697trl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trl.values = true := by
  decide +kernel
theorem c697trr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trr.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c697trl c697trr (by decide +kernel) c697trl_closed c697trr_closed
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 2190247257
noncomputable def c698tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c23030bf0f1c03c4f0f1003080031c00c7000c000c3c030f003000f1
noncomputable def c698tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccfc333fcf380333c0ccc33ceccf38c3c200f0b03c2f0f08f3ce
noncomputable def c698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c698tll c698tlr
noncomputable def c698trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffccc30f30fccf3f333fccf0f3333ccff333cccccf33303ccfcf33
noncomputable def c698trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cffc03cc0cff033cf3f3fcfcc33f33c3cff0f3ccfccf00f
noncomputable def c698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c698trl c698trr
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c698t⟩
theorem c698tll_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tll.values = true := by
  decide +kernel
theorem c698tlr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tlr.values = true := by
  decide +kernel
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c698tll c698tlr (by decide +kernel) c698tll_closed c698tlr_closed
theorem c698trl_closed : every (GhostNGram.checkLocal c698M c698S 2) c698trl.values = true := by
  decide +kernel
theorem c698trr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698trr.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c698trl c698trr (by decide +kernel) c698trl_closed c698trr_closed
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 2) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 2203047257
noncomputable def c699tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c5c00158aa737000562a00014a50c0a7988003bb900000194c080005294a260000000ca062e500002819b940000a05317000050c0000000060331700001809cdc00014323988003bb9
noncomputable def c699tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9ce63bd29980000ca648302623bd299a339de94a4e9ce77a5293a3398ef4a669ce74a52939319d294a4e8ce74a5293a73c8077a4600137a5291931c8077a4602634a52939319de94a4e
noncomputable def c699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1294551622) c699tll c699tlr
noncomputable def c699trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c674a5274e339d2949d39ce602b32ec09880accbb8ce602b32ec098d2949d34c7200162cc004d29489b00137a5226c09880037178e620001c5e79880007170012019626e73c80058b3
noncomputable def c699trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2339800375f9ce6000dd7e33980779d39ce63bd274d31980779d39ce601de74c0988ef49d34c663bd274e339de949d302637a5274d319de949d39ce77a5274e3398ef49d3
noncomputable def c699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695581223379) c699trl c699trr
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86533251) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xee3bd2f4a529400ca00140018000), (unpackWindows 12 3 5 0x9cf298e6739c6734c673cc639881319cdc98b80048000), c699t⟩
theorem c699tll_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tll.values = true := by
  decide +kernel
theorem c699tlr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tlr.values = true := by
  decide +kernel
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1294551622) c699tll c699tlr (by decide +kernel) c699tll_closed c699tlr_closed
theorem c699trl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699trl.values = true := by
  decide +kernel
theorem c699trr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699trr.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695581223379) c699trl c699trr (by decide +kernel) c699trl_closed c699trr_closed
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86533251) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 2219047257
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f8f0fefc00bc0c200f0800f13c3c7c00c000c3c030c00c7f0f1
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00f3c33ff0f30cfccf00f3cccff3330cff8f3fefcff80f33
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 2) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 2222247257
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffbf0f1f030803c2c00c400f1000c3c030f0030f0f1
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0cfcff00f3c33c0f33fcff8f333fcccff0f3
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 2) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 2177447277
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0cf3c0cff03303ccc03c2f00cc00f1000c3c00cc000b3033
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 2) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 2177447297
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cfc3c2c00cc3033c03c403c2000c3c00c003c703c2
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33f33f3fcfccf0cf3fccfff3303ccf0f33f3ccc33f3
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 2177455337
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f33c33c03c20033430cd03cccc00cf0030f030000c030300003000f1
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 2) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 2177479337
noncomputable def c705tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc300f000fc0f330000c300303c0c0ff30
noncomputable def c705tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc400f1303c7c3ccc3fc3c00cf0333cfcc
noncomputable def c705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c705tll c705tlr
noncomputable def c705trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc0fc20ff0803c233fc430cd0f33433c2
noncomputable def c705trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf0cf3cf3c0f0f0ffccc00f30c3ccf0f
noncomputable def c705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c705trl c705trr
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0x3c3300), c705t⟩
theorem c705tll_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tll.values = true := by
  decide +kernel
theorem c705tlr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tlr.values = true := by
  decide +kernel
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c705tll c705tlr (by decide +kernel) c705tll_closed c705tlr_closed
theorem c705trl_closed : every (GhostNGram.checkLocal c705M c705S 2) c705trl.values = true := by
  decide +kernel
theorem c705trr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705trr.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c705trl c705trr (by decide +kernel) c705trl_closed c705trr_closed
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 2177495337
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0cf0c33403c203ccfcc0c00c300c30000c0f030f003000f1
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0xf0c0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 2177519337
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3333c3ccf3c33cc0cf0c33c0cc033c0ff30003c0fc30000c0f0303ccc3c00c
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c3ff300c3cfccf03ccc03c203f0830cd003c403f10f33433f3
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249804) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 2) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249804) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 2177535337
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0cf0c3f403c203ccc300c3c030000c000c0f030f003000f1
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 2) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 2177575337
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f33c33f33c33c03c2033c430fd03ccc03ccf3033cf0c03cc000303c0c0fc30f003000f1
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 2177583337
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ccf3f33c0ccf0c33cf0cf3330ff30f0030fc30000c0f0303ccc3cc0c
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf0cfcc3ff33f33c03c203f083cfd03fc430fd00ff40f33
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 2177599337
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf3033c30c003300330000c0f0303f0c3c00c
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cf0cf3f33c0f33033c430fd00f0833f3
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 2196647357
noncomputable def c712tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3030030cf0fc3cff0f0033cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c712tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3313fcc4f031030c4fc31f3333c3cc03c33cf0cf0333cfcc
noncomputable def c712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c712tll c712tlr
noncomputable def c712trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc0f330f33833ce0ff3800c200f08f3f13c3c4fcf13ffc430ce
noncomputable def c712trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3cff0f3c33cfccf3c03cfc0f0f3cc33f30ffccf30f
noncomputable def c712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c712trl c712trr
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c712t⟩
theorem c712tll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tll.values = true := by
  decide +kernel
theorem c712tlr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlr.values = true := by
  decide +kernel
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c712tll c712tlr (by decide +kernel) c712tll_closed c712tlr_closed
theorem c712trl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trl.values = true := by
  decide +kernel
theorem c712trr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trr.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c712trl c712trr (by decide +kernel) c712trl_closed c712trr_closed
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 2) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 2228647357
noncomputable def c713tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3033c30cf0fc3cff0f0033cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c713tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf313fcc4f0313f0c4f331f0f300fccf0333cccc00f33cfcc
noncomputable def c713tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249612) c713tll c713tlr
noncomputable def c713trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc0f330f3f833fe0fff80cc200f08f3f13c3c4fcf13ffc430fe
noncomputable def c713trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3cff0f3c33cfccf3c03cfc0f0f3cc33f30ffccf30f
noncomputable def c713tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c713trl c713trr
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c713t⟩
theorem c713tll_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tll.values = true := by
  decide +kernel
theorem c713tlr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tlr.values = true := by
  decide +kernel
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249612) c713tll c713tlr (by decide +kernel) c713tll_closed c713tlr_closed
theorem c713trl_closed : every (GhostNGram.checkLocal c713M c713S 2) c713trl.values = true := by
  decide +kernel
theorem c713trr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713trr.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c713trl c713trr (by decide +kernel) c713trl_closed c713trr_closed
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 2) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 2196647377
noncomputable def c714tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330cc030c0cf0330f0cfc033000c3030ccc000c
noncomputable def c714tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f008ff1ffc400203c4cf1fc330cccf33cf1
noncomputable def c714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c714tll c714tlr
noncomputable def c714trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc333ff3803330cfc0e0f3800efc083c23038fce
noncomputable def c714trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cc0ff03ff0f3fcfff3fccccf3f3cc00f
noncomputable def c714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c714trl c714trr
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c714t⟩
theorem c714tll_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tll.values = true := by
  decide +kernel
theorem c714tlr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tlr.values = true := by
  decide +kernel
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c714tll c714tlr (by decide +kernel) c714tll_closed c714tlr_closed
theorem c714trl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714trl.values = true := by
  decide +kernel
theorem c714trr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714trr.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c714trl c714trr (by decide +kernel) c714trl_closed c714trr_closed
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 2228647377
noncomputable def c715tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cc333330ccfc300c03300f0c3c033000c3030ccc03f0
noncomputable def c715tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc020fc4ff1ffc40f133c4fcc0f333ccff33cf1
noncomputable def c715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c715tll c715tlr
noncomputable def c715trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc333ffbffe00ccf3efcf83c23c0bf020cf83fe
noncomputable def c715trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf303fc0ffc3cff3ffcccf33ccff33f3cc00f
noncomputable def c715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c715trl c715trr
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c715t⟩
theorem c715tll_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tll.values = true := by
  decide +kernel
theorem c715tlr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tlr.values = true := by
  decide +kernel
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c715tll c715tlr (by decide +kernel) c715tll_closed c715tlr_closed
theorem c715trl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715trl.values = true := by
  decide +kernel
theorem c715trr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715trr.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c715trl c715trr (by decide +kernel) c715trl_closed c715trr_closed
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 2231847377
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c400f10c3c7c3ccf0333ccccf3f33c30cf0033cc0c30cc00030300c0cc3033cc3cf0c
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c3c0f0ffcc300f3c33c0f3303f0803fe3fc08f0023f008f30200f0833f3
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 2) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 2177447397
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cffc0cc0f330cfcc03c2000c3c00c003c4f033
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 2) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 2177455437
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033403c2c03c400cdc0337003cf00f33030000c03030000f000f1
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c33f3ccfcff3f3f3cccff33f0f080f33c3ccfff33
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 2) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 2177479437
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc03c2c0f0bc3c2003c700f1000c33030f00f3c0cd
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cffcfcf000f3c33c33f3f3cccff33ffccf33f3
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200499) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200499) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192
