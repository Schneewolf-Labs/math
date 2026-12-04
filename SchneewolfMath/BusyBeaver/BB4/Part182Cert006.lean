import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part182
noncomputable def c715M : Machine 4 := unpackMachine4 14143589257
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303340ccd303c40cf1333c7330c300c7300c000c0300c0cc3000f1
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fcccffcccf800ff303fc303ecc0f83332cc0c80332cccc8333e
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 2) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 14143669257
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f4c3fd0ff30c031000c0300c0cf3000f1
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0cff83ffe003fc3ff2cc0c833f203fc8303e
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 2) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 14335685257
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0f0fe0f0cfc330fb0f130cb03100c0c0c03c40fe
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 14399685257
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0f0fe0f0cfc330fb0f130cb03100c0c0c03c40fe
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 14655685257
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0330c33c303cf80ff20c0f8c0fe033cb303200cc8c031000c0300c003c403f2
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 15039685257
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec3c4c3230fb03100c0c0cf0300f1
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffff30fcf3f33fcc0ff
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 15295685257
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c83f2cfc80f100c0c0cc0c70f1
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffcfccff303ff3fe03fb0fe0ff83f3
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 14525445277
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0ff33fc00330fbc3e03ffcf1c3c4cf1f030030c0c0c0c03c7002
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 15165445277
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fef00f8303e03fc400f10cfc4c00203f30f0cc0cf300ff0000c0c0f00c0303fcc
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc0fff0ffcc33f303fcc00ffc00cccffe0fff833fe00ff8c3fe03ff8f0f3
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 15357445277
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fecffb002c0f8c3e3f300f100c0c0c33330f1
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fcf3f303cf0f333ccff3
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 14141813277
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80ffc30b002cc08c3e03c4c0c3c3033000c0c303cc00cd
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 14141821277
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10c30f0c0cc4f3000c0c300cc0c0c
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e3cfb0c2c00b3020308cc2
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 14141829277
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80ffc308302cc08c3e0334f0c03c4f3000c0c303033002
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 14141909277
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3e3cf83c2cc0b0c2cf080fd3c300f13cc003030c03303033002
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 14141973277
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f80ff3008002c00bc020034c3103c4c0c00c000c00c4c0d
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 14142077277
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc00bc0230f80f100c0c0c30c4c3d
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 14526085277
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cf80c300f8f02c308c3e30080f1c008c0c00c03303c33302
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 14590085277
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b002300833100c0c0c3c300f1
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e030cc3ec308cc200f833e
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 14718085277
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc303030cf3e00f8c3e000cf02300b30203c40303030f0cc00b0c2
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 15166085277
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03e0fc700230083cc3f30c0c00c03f033300f1
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33cc3f33fcf3fe3ff8cfe03fb0fe0ff80f3
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 14526245277
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e000cc0303c400200c000c3033002
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 14654245277
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b0020c080f100c0c0c3c30002
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf03030c00300f8c3e3cf8c03
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 15166245277
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30fb00203c43f100f8ccc0f30c0c00c03f00330fcc
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33cc3f33fccffe30cc3fec3f8cfecff80f3
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 15294245277
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2cc080c2c3080f100c0c0c3c33002
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf330fccc3330f8f3e03f8333
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 14142613277
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc303e0ccf800ff300c8c0f2303340ccd33334ccf2
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 14142621277
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc7c0c00c0c303030331
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3e03fccf203370cdc0cbcf2
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 14655045277
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3003fc30c300cfb30030330c0332300f800f1000c0300c300c8303e
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 15295045277
noncomputable def c742tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c4ccc00c0c0cf033ccc
noncomputable def c742tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f8c3e03fbff20fcb3f23fcb03e
noncomputable def c742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c742tll c742tlr
noncomputable def c742trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3cc3f3cfccc33cff8ffefff8cf3
noncomputable def c742trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c742trl c742trr
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c742t⟩
theorem c742tll_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tll.values = true := by
  decide +kernel
theorem c742tlr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tlr.values = true := by
  decide +kernel
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c742tll c742tlr (by decide +kernel) c742tll_closed c742tlr_closed
theorem c742trl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742trl.values = true := by
  decide +kernel
theorem c742trr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742trr.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c742trl c742trr (by decide +kernel) c742trl_closed c742trr_closed
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 14143397277
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03230f80f100c0cf030303cd
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 14143413277
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30f8f3ec3cb032cccb3f203c4c0c3c30cf000c03303fc03cd
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 14143477277
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fbffdc0c80ff0ff7c0c03c7cf000c0cf03030ffd
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 14527685277
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3fe0f0cc3ecfc8ff23cfb0f2c0cb3323c300300cc0c0c03c4cf2
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 14591685277
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fcff230f83fe03c703200c0c0c0cc4cf2
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 14719685277
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cb332c3c80f100c0c0c3c33032
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3030f0c3fe3fc8c3e3cf8003
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 15167685277
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2c0f80f10fc703233303cc00c03f03030fcc
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccf30fccff30ffb3fe03fb0fe33f8ffe
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 14527845277
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203c7032ccc830c00c03303030f0c
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c33f0cf3e0fcb3f230f8cc3
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 15167845277
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30f80f10fc703233303cc00c03f03030fcc
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f33fcc0ffcff8ffec3f8cfe0ff8cf3
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 14333765297
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0ff33ff00330fbc3e03ffcf1c3c4cf1f030030c0c0c0c03c4002
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 14335685297
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f20fcb3f2c3c403200c0c0c03c40f2
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff3c33f0c0ffcffb00303fb0fe0ff83c3
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 14590085297
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ec00c0f100c0c0c30c7c02
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 14653765297
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e000f00303c400200c000c3030c02
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 14654085297
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc0c3c30f00330f8f3ecc0cf02300830203c40303030f0c000803e
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 14655045297
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff003f00cc3200c0c0c03c4c3e
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 14655685297
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc8f3203c80f100c0c0c3c30c32
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c3cf0f3033cf80fec00f0c3
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 14655845297
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fb00303c40303030c32
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 14910085297
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3ec0cc0ff03c70f100c0c0c30c7c02
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 15293285297
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303ff03303f83fe33cc3c2c0f80f100c0c0c3308c3e
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 15293765297
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc203c4cc20f0830c00c03303030f0c
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f3cfcc0f33cfb033cccf0f3
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 15294085297
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc20c08cc20f080f100c0c0c3c30002
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0f3cfcf3330cf8f3ec0cc0f3
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 15295365297
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ec0cc0f100c0c0c0f30cf2
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 15295685297
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3fec0cc3f333c83f200c0c0c03c4c3e
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 14142181357
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0230f80f100c0c0c30c403d
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 14143781357
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f7cf103c4cf100f7ccc30c7c0c00c0c0c3333c31
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3e33fbc323cf7f3d30fbcfe
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 14588965377
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fc0c303fcc3e330803ef0f8cf10cc40f13030030c0c300cf030c02
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 14590565377
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e30f80c30cc40f100c0c0cf030cf2
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 14590885377
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fccff30fbc3e030c0f133cbc0c00c0c0c0cc403e
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 14653125377
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e030c30200c0c0c03c403e
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 14654725377
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fccff30fbc3e030ccf10ccbc0c00c0c0c03c403e
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 14908877377
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fc03f03fc33330fbc3e03cc0cd33c4c0df03003030c0c0c03c403e
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 15036869377
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3030f0c03c7cf000c3c30fcc3ff0
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3e00f8c3e0cf80f3
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 15036949377
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f13c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff30fcf3f03fc3fe03ccc3e3ff403e3cf83f3
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 15293445377
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc3c200c0c0c03c403e
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 15295045377
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03cc0ff03c43f200c0c0cf03003e
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 14141501397
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c303033331
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcc3ec334cc2f30803f
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 14141189397
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0c08c3e00fc0f100c0c3030300cd
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 14268877397
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f830300fc0f100c0c3030300cd
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 14908877397
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd33c4ff1ff33c0cf3300f1ffc3cf03fc3c3000c0c3033c0c0c
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfcc3f0cfc0ff0ccfcfefff8c3e0f34fcdf0f803f
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 14141861397
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c0c00c0c30f0c3c0c
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ff0fcc3e33f7cfdf00803f
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 14142181397
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f7c3d3033c0c00c0c30f0c3c31
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3f03fccfff0f803ff3f7c0230f8c3f
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 14143461397
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fdf0c40f130f4c0c3330cf000c0c30f3c3ccc
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f03fc03f0cfcf3ffff7c32f3f43fd3ff4c3e
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 14143781397
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdf0f40f130f40fdf330c0c3330cf000c0c30f3c3c31
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff03fcf3ffcfc3ff00fccfef3fbc323ff7ffd30f833f
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 14332869437
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3e030cc3e3f3403e0cf80f130f0f3cf3c0030f0c3f30ffc0ccd
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 14524869437
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3e030cc3e3334fcd0cf8f3cffc0c3cfcc0030f0c0330f3c00f1
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 14716869437
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc303030cf3e3f34c3e0cf8003
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 14844869437
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cf80f330f8ccd3f3433e3cf3ff030f3f3000c3c30f3c00f1
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 14908869437
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d30f0f3c03c7cf000c3c30fcc3ff0
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e03ccc3e3334fcd00f833e
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 14972869437
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cf80f330f8ccd3f3433e3cf3ff030f3f3000c3c30f3c00f1
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 15036869437
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3e3f34c3e0cf80f3
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 15164869437
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf13ff3ffc33f0f3cfcf3cfc30f03f0ffc3f3000c3c30f3c3c3c
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33ffcff03cccfe3ff80ff3cf8c3e0cf8fcd3337ccdff37f3e
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 15228869437
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1fff00f1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fc3ff03fcffe03cccfffcf833e3cfbfcdf334fcd30f8cfe
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 15356869437
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc0f30fcc33e3f34c3e3cf80f130f0f3cf3c0030f0c3f30ffc0ccd
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 14268877437
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f13ff0cfcf3f3ffc30f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcf3f0c0c33ffcfcc3e33f8fcdf3343cdff34ffe
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 14908877437
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd3fc4ccd03c7cfcfff0cf130f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff03fcf3ffcfccff0ccfcfefff8c3e3f37fcdf0f833f
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 14142181437
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30fbcfdf00bc3ef0f7c3103c4c3c00c3c30f0f0cfd
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 14143781437
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f3c3103c7c3c00c3c3030f0cfc
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03fc3ff3ffccfef3f7c3230fbcfe
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 14204949437
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff0ffcfff3ffbffef3f4c3e0ff83c3
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 14332949437
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0fe0ff83c303c4cfd00c3c3030f0c3e
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 14396949437
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03fc3ff3fffffe30f83fe3ff83c3
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 14524949437
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3fe0f0cc3e33f4ffd3cf8f3cffc0c3cfcc0030f0c0330f3c00f1
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 14716949437
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3030f0c3fe3ff4c3e3cf8003
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 14844949437
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03fc3ff3fffffe30f83fe3ff83f3
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 14908949437
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e0ff83f303c4cfd00c3c3030f0ffd
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 14972949437
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff0ffcfff3ffbffe30f8cfe0ff83f3
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 15036949437
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcffffff83f330f83fe3ff80ff
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 15164949437
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7cfc3ff3ffc30f3c3c00c3c300fc0cfc
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3f303fc3ff0ff8ffef3f4c3e33fbffe
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 15228949437
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff0ffcfff3ffbffe30f8cfe0ff83f3
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 15356949437
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f83fe0fcc0f100c3c3030f0cfd
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 14140957437
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff03ffcfd30f83ff03c4cfcf3f0c3c00c3c30f0f0cfd
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 14141989457
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff0020c0f800f1000c0303c3c0c4f00d
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 14142069457
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff00ffff0020c0f830fe3c0c400f1000c0303c0c3f0f03d
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 14142077457
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff008c3e03fc0f130f7c3c00c0c3cf0c7c3d
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 14142085457
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3ef0f80fff0c40f100c0c3cf0f3c02
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 14142309457
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c337f0cd3c3c7f031003c7f0f1fccf0333c3ccf0303c000c3f030fc0f0f031
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcff033fcf0fffc3fc3cfffc0fff33e3c0fc333e0c0fbf03e3ccf800ff
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 14142389457
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff03ffc33fefc008303e3c0fcf031003c4303c000c3f0300cff0f0fd
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 14142397457
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c7c3df0f0cfc00c3c3030f3cfc
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff008c3e30fccff
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 14142629457
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f13c33400f13c0c7f0313c3c4333c3ccf0303c000c3f030fc0f3f33c
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcffff3fc0cff3c3fff0ff0f3fcf33efccfbf03efc0c8303e0ccf800ff
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 14142709457
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f4f031003c4f0fd0cff0f3fc000c3f0300c0f3f3fc
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff03ffc3fff3fffff3fe0c0f833fe3cff800ff
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 14142717457
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f3c3103c7c3c00c3c3030f0cfc
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff3f7c3230f8cff
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 14655045457
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc0303fc0f1f0cbc3c00c0c3cf0c4c3e
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 14143429457
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0fbc3230f80ff03c7cfcf0c7c3c00c0c3c33f3c0d
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 14143509457
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f8c3e33f80fff0f7c3103c4cfc00c0c3cf3f3c32
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 14143589457
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cdfc334f0f1fc0c400f1fc3c4f33cfccf3f03c000c0303c0ccf0f031
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3fffcfffc3fc0cff0f3fff33e003fc333e0c0fbf03e3ccf8f0ff
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 14143669457
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff03ffff0320c0f833fe3c0c400f1000c0303c0cff0f0fd
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 14143677457
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c0c3cf0f3cfc
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0c8c3e03ffcff
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 14143693457
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f037c3103c4cf1f0f0cfc00c303030f3cfc
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff3f80ff30fbc3e33f8cff
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 14143733457
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcfe30f8cfe03ffc0df0c40f133f003030f3c3cf3f3c32
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 14143749457
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0c40f1f034cfc00c0c3cf0f3cfc
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0f8cfef3f8cff
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 14143773457
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f3c3103c7c3c00c3c3030f0cfc
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03fc3ff3ffccfef3f7c3230fbcfe
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 14143781457
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f8c3e33f80fff0f7c3103c4cfc00c0c3cf3f3c32
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 14143789457
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f8c3e33f80fff0f7c3103c4cfc00c0c3cf3f3c32
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 14143813457
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f8c3e33f80fff0f7c3103c4cfc00c0c3cf3f3c32
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 14143821457
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd03c43f1f0f4ffcfff0cfc00c0c3cf3f3c31
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffe03fc3ff30f8cfe3ff7ffdf0cbcfe
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 14143829457
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f8c3e33f80fff0f7c3103c4cfc00c0c3cf3f3c32
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 14143837457
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0c40f1f0f4cfc00c0c3cf0f3cfc
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfe03ffcff
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 15357445477
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03c7c0230f8cfc00c0c3cf0f3cfc
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33cfcf303ffcff
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 14142077477
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff008c3e03c403030f0c3d
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 14142085477
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03c403030f3c02
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 14142397477
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080f133f7cfdf0f0cfc00c3c3030f3cfc
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0f8c3ff0fccff
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 14142629477
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0cd3c0cbf33c003c4f0cdfc0f0333c000c3f0300c0f0f33c
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcffff3fc00ff033fc3cff0ccf8f33e3c3cbf0f20c0fbf33e
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 2) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 14142709477
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303e3c0cbf0323c3f7f3fc003c7f0fd0cff0f0fcfc3f0303c000c3f030fc0f0f3fc
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0fff3c3fff3fe003fc33fe3c3fbf0fe3cffbf0ff
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 2) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 14142717477
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3f00f133f7c3c00c3c3030f0cfc
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30fbc3e03ffcff
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 14655045477
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3ef00c0ff03c7c3200c0c3cf0f0c3e
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 15295045477
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03c7c3230f8cfc00c0c3cf0f3cfc
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc3303ffcff
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 14143677477
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4cfc00c0c3cf0f3cfc
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30fbc3e03ffcff
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 14143685477
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80f1f0c8cfc00c0c3cf0f3cfc
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfe03ffcff
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 14335685497
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f20c0f800f1f00c8f0f20cff0f3fc000c0303cfc0f3f3fc
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff0ff03ffc3ffffc00c00ff3cffbf3fe3c00cf0ff
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 14588957497
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0303c403030f0c3d
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 14652805497
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c0ff03c403030f0c3e
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 14716869497
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30f8f3c03c4ccdf3c3ff000c3c30fcc0c3c
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03ffcc3ff0cc3f0c0ff033cf8003f00c0c3
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 14716949497
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd30f8f3c03c4cfdf3c3ff000c3c30fcc0c3c
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3c3ff0cc3f0c0ff030ff8003f00fcc3
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 14844869497
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdfff3f3cf3f00f1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff33ffcfffcffff3f0fc0ff03cfc33fcccf3e30f833efcfbcf3
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 14844949497
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0fff3fc3fff0cc3f30ff8ffefffbc3f
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 14910085497
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc3303fc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 15164869497
noncomputable def c858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3cf000c3c30fcc03f0
noncomputable def c858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ccdf337ffc33f3cfc3ff00f1
noncomputable def c858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c858tll c858tlr
noncomputable def c858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33ffbc33fccff3e30f833e3cf8cfe
noncomputable def c858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffc0ffffcfc3ffcfccff
noncomputable def c858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c858trl c858trr
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c858t⟩
theorem c858tll_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tll.values = true := by
  decide +kernel
theorem c858tlr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tlr.values = true := by
  decide +kernel
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c858tll c858tlr (by decide +kernel) c858tll_closed c858tlr_closed
theorem c858trl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858trl.values = true := by
  decide +kernel
theorem c858trr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858trr.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c858trl c858trr (by decide +kernel) c858trl_closed c858trr_closed
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 15164949497
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40f13ff3ffc0fc7c3c33f03f000c3c3030f3cfc
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03ffcff0fffc330fccffe33f83fefffbc3f
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 15228869497
noncomputable def c860tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c860tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340f1f3f0ffcfff03f1
noncomputable def c860tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c860tll c860tlr
noncomputable def c860trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33ffbc33fccff3e30f833e3cf8cfe
noncomputable def c860trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffc0ffffcfc3ffcfccff
noncomputable def c860tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c860trl c860trr
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c860t⟩
theorem c860tll_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tll.values = true := by
  decide +kernel
theorem c860tlr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tlr.values = true := by
  decide +kernel
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c860tll c860tlr (by decide +kernel) c860tll_closed c860tlr_closed
theorem c860trl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860trl.values = true := by
  decide +kernel
theorem c860trr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860trr.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c860trl c860trr (by decide +kernel) c860trl_closed c860trr_closed
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 15228949497
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00f10fc4cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03ffcff0fffc330fccffe33f83fefffbc3f
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 15292813497
noncomputable def c862tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff0f0fcfc3f033fc0c0f3f03c000c3f030f00f030fc
noncomputable def c862tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f8303ef03f830fe003c4f0cd0fff0fffcffff3f0cd
noncomputable def c862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c862tll c862tlr
noncomputable def c862trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fcf3f3fcfccf03fcc0ccf0330fff8fffeffffbf033
noncomputable def c862trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff3c3fff0ff00ffff3ff
noncomputable def c862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c862trl c862trr
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c862t⟩
theorem c862tll_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tll.values = true := by
  decide +kernel
theorem c862tlr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tlr.values = true := by
  decide +kernel
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c862tll c862tlr (by decide +kernel) c862tll_closed c862tlr_closed
theorem c862trl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862trl.values = true := by
  decide +kernel
theorem c862trr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862trr.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c862trl c862trr (by decide +kernel) c862trl_closed c862trr_closed
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 2) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 15292829497
noncomputable def c863tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fc3c3f3f0fc0cff3f03c000c3f0300c0f030fc
noncomputable def c863tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fe0c3f8f0fefc3fbc03e003c4f0cdfc334303e
noncomputable def c863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c863tll c863tlr
noncomputable def c863trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff3c0fff03f003fcf0f3fcff8f033fc0cff0f3
noncomputable def c863trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ff00ffc33ff3cffc0fff
noncomputable def c863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c863trl c863trr
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c863t⟩
theorem c863tll_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tll.values = true := by
  decide +kernel
theorem c863tlr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tlr.values = true := by
  decide +kernel
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c863tll c863tlr (by decide +kernel) c863tll_closed c863tlr_closed
theorem c863trl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trl.values = true := by
  decide +kernel
theorem c863trr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trr.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c863trl c863trr (by decide +kernel) c863trl_closed c863trr_closed
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 2) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 15292837497
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc3c40cdc334cfcf3f3c3000c0c3030f00f1
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc3fc3ffcfff03ff0ffc3333fbcfe00fc0ff
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 15292853497
noncomputable def c865tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f3f33c0c3f0f0fcfc0f0333c000c3f0300c0f0f33c
noncomputable def c865tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fe0c0f830fe3c3f8f0cd3cff3f3fc003c7f0cd
noncomputable def c865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c865tll c865tlr
noncomputable def c865trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffc3ccf03ffc0fff0333cffbf3fe3c0ccf0f3
noncomputable def c865trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff03ffc3fff3fffcf3fffc3fc03ff0cffff3ff
noncomputable def c865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c865trl c865trr
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c865t⟩
theorem c865tll_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tll.values = true := by
  decide +kernel
theorem c865tlr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tlr.values = true := by
  decide +kernel
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c865tll c865tlr (by decide +kernel) c865tll_closed c865tlr_closed
theorem c865trl_closed : every (GhostNGram.checkLocal c865M c865S 2) c865trl.values = true := by
  decide +kernel
theorem c865trr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865trr.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c865trl c865trr (by decide +kernel) c865trl_closed c865trr_closed
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 2) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 15292869497
noncomputable def c866tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fc0cff3f33c0c3f0f0fcfc0f0333c000c3f0300c0f0f33c
noncomputable def c866tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fefc3f8f33efccf830fefc334303efcff000f13c334333e
noncomputable def c866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c866tll c866tlr
noncomputable def c866trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fcf03ffc0fc00fffc0ccf0f33cffbf3fe3c0cff0f3
noncomputable def c866trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0f3fcfcffff3fcf3ff
noncomputable def c866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3327) c866trl c866trr
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c866t⟩
theorem c866tll_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tll.values = true := by
  decide +kernel
theorem c866tlr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tlr.values = true := by
  decide +kernel
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c866tll c866tlr (by decide +kernel) c866tll_closed c866tlr_closed
theorem c866trl_closed : every (GhostNGram.checkLocal c866M c866S 2) c866trl.values = true := by
  decide +kernel
theorem c866trr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866trr.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3327) c866trl c866trr (by decide +kernel) c866trl_closed c866trr_closed
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 2) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 15292893497
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3f00f133f7c3c00c3c3030f0cfc
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc3f33fbcfef0cc0ff
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 15292909497
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f133f7cfdf0f0cfc00c3c3030f3cfc
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff33fbcfef0cccff
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 15292917497
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4cfc00c3c3030f3cfc
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc3f33fbcfef0cc0ff
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 15292933497
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133f43fc3ff3ffcf0f0cfc00c3c3030f3cfc
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cfc3f30f8cfef3f80ff
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 15292941497
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff43f1fff00f133f4cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03ffcff0ffcffef0cccfefff4c3ef3fbc3f
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 15292949497
noncomputable def c872tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0f0fcfc3f3f03c000c3f0300c0f030fc
noncomputable def c872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f830fe3c3fbf0fdfcff000f13c3f4303e
noncomputable def c872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c872tll c872tlr
noncomputable def c872trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fff03f003fff0333cffbf3fe3c0ccf03f
noncomputable def c872trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ff00ffc33ff3cffc0fff
noncomputable def c872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c872trl c872trr
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c872t⟩
theorem c872tll_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tll.values = true := by
  decide +kernel
theorem c872tlr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tlr.values = true := by
  decide +kernel
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c872tll c872tlr (by decide +kernel) c872tll_closed c872tlr_closed
theorem c872trl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trl.values = true := by
  decide +kernel
theorem c872trr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trr.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c872trl c872trr (by decide +kernel) c872trl_closed c872trr_closed
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 15292957497
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4cfc00c3c3030f3cfc
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc3f33fbcfef0cc0ff
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 14141501557
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c3030f3331
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ffcc203370cd3308c3e
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 14141189557
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0c08c3e03c403030f00cd
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 14268877557
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f830303c403030f00cd
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 14908877557
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff10337ffc03c4cf130f3c3c00c0cf03fc3cfc
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3330cfc0fff0fbcfe0f34fcd30fbffe
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 14142181557
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ef3f7c02f0f80fd30f7c3df0c403030f3c3c03c4cfd
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 14143781557
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f40fdf3f3c3100c0c3c33f00f1
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff0ffcfff30f8cfe3ff7ffdf0cbcfe
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 14205445577
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f80fe0f0c0f100c0c3c03f03c2
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 14207045577
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc03f0cfc00c0c3cf0f3cfc
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0ff8ffe30f80fe33f83c3
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 14268837577
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0fe0f0c03f03c40cd00c0c3030f0c3e
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 14268877577
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f83030f0c0cd00c0c3c03c4c3e
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 14268909577
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0fd00c0c3c03c4c3e
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 14268917577
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f03fc3c330f80fe30fc0fd33f4c3c00c3c3003c7cfd
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 14396805577
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c303c403030f0c3e
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 14588965577
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303fcc3e3308fc203fb3fc0cc4c3c00c303cc3f00f1
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 14590565577
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffc0cc4cfc00c0c3cf0f3cfc
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff83c303fccfe3fc8c3e03f83fe
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 14590885577
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc8c3e0cc40f133cbcfc3ff3c3c00c0c3c33f3ffc
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3c303fccff0ff8ffe03f8cfef3fbffe
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 14591045577
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f833f20ffc80f313fff3fffc003c7f3fc0cff0f3fc3c3f000300c0f3f03cfc3f03ffc
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff03ffc3fff0cffc00ff3c3fcf3ff00f0c3ffe3fff8f3fe3c3f833fe03ff80fc3
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 14653125577
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff0ff80fe33f8ffe0c080f10fc4cfc00c0c3c3ff0c3e
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 14654725577
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8c3e03c4cf13fc7cfc3ff3c3c00c0c3c33f3ffc
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3c303fccff0ff8ffe03f8cfef3fbffe
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 14908837577
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb0cd3337ccd03c70f100c0c3030f00cd
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03fcff3c3f83f3cfcfff3
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 14908877577
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd33343cd33c7ffc03c4ff1f3f3c3c33f0ff000c0cf030f0ffc
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3f30cfccfffff83fe3ff8cfef0f80fef3f8333
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 14908909577
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd30fbffc03c4cfd33f3cfc00c0c3cf0f0ffc
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f303fccff0ff8ffe03f8cfef3fbffe
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 14908917577
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f03fcc3e03f83f303c4cfd00c3c3030f3cfd
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 15036805577
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3ff3ffc03c4cfc00c0c3cf0f3cfc
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f333f83fe3ff80ff
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 15293445577
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff03f83fe0fcc0f10f08cfc00c0c3c3ff0c3e
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 15295045577
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23ff3ffc03c4cfc00c0c3cf0f3cfc
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffe03f8cfe0ff83f3
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 15421781377
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e003fc00020c00b3002300c400f1000c0000c30030300d
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 2) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 15421781577
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc37330d0c0340cf1333c7300d003c4c33c300c4c03c000c0033000cf0c0f1
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff333fc00ff0ccfb333e303ff3cc20c0f80cc20c30b30c20f30b303e
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 2) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part182
