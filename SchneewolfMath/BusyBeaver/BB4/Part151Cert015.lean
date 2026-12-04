import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c1706M : Machine 4 := unpackMachine4 14100708677
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc30e30ffcc23f37c02fc0bfc2
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 14119908677
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffcf8c3f0cfbccdf008f3ef3c40f133c4c3c00c3c30f0f0ccd
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 14132708677
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13cf0cfc3ff3cf0ffc3f3000c3c3003c0c3c
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffcfbcfefffbfc2f0fbf023f37c02f30833e
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 14135908677
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33e30ffcc23f37c02fc0bfc2
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 14337516677
noncomputable def c1710t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f003fc03c33c0080f030c0fc00f10c33430f0000c0f0300c0f003cd
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1710t⟩
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710t.values = true := by
  decide +kernel
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 14465516677
noncomputable def c1711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff030f0f3c33c3cf000c3c30fcc0ff0
noncomputable def c1711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30330fc33ffc0bcc20f34fcdf00bfc2
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1711t⟩
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tl.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tr.values = true := by
  decide +kernel
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 14593516677
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13337ff030f0f3c33c3cf000c3c30fcc0ff0
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc0030c0cc3ffc0bcc23f34002f00bfc2
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 15169516677
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff030f0f3c33c3cf000c3c30fcc0ff0
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc33330fc33ffc0bcc20f34fcdf00bfc2
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 15233516677
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13337ff030f0f3c33c3cf000c3c30fcc0ff0
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc33330fc33f030bcc23f37c02fc0bfc2
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 15297516677
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13337ff030f0f3c33c3cf000c3c30fcc0ff0
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc0f30fccc3ff30bfc23f37c02fc08333
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 14126372677
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33fbcfdf00bcfe03c4ffcfff0c3c00c3c300ff0cfd
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 14084788677
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c70fc03c70f130f3c3c00c3030f0c00fc
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcfceff38c3f30383ce33f7cfdf00b3ce
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 14094388677
noncomputable def c1718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0083ce30fc0f100c3c3030f0cfd
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1718t⟩
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  decide +kernel
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 14100788677
noncomputable def c1719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc0c3c3cf3f3000c3c300cc3cf0
noncomputable def c1719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3ce30ffcc23ff7c02fc0bfc2
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1719t⟩
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tl.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tr.values = true := by
  decide +kernel
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 14116788677
noncomputable def c1720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffff8c3f0ffbc02f0f8ffe33f7cfc03c4c3c00c3c3033f3cfd
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1720t⟩
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  decide +kernel
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 14119988677
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc020ff80f100c3c3030f0cfd
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 14123188677
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffff8c3f0ff8cfef3f8ffef008cfdf3f4c3c00c3c3003c7c3e
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 14126388677
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfffff83fe3ff8c3ff3f40f133f4c3c00c3c30f0f3c02
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 14132788677
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f0ffbffef0f8cfdf00bcfe03c4cfc3ff03f000c3c3030f03f1
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 14135988677
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f0ffbffef0f8ffdf00bcfe0fc4ffc03c4c3c00c3c3033f0cfd
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 14084796677
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf133f3cfc03c4c3c00c3030f0c3c3c
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fc3ff3fffc0e33f7cfdf008c3f
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 14100796677
noncomputable def c1727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc02f038c3f33f00f100c3c3030f0cfd
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1727t⟩
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  decide +kernel
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 14103996677
noncomputable def c1728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3fff00bc0e30fc0f130f4c3c00c3c3033f0cfd
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1728t⟩
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  decide +kernel
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 14110396677
noncomputable def c1729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc02f038c3f33f00f100c3c3030f0cfd
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1729t⟩
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  decide +kernel
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 14116796677
noncomputable def c1730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffc02f0fbc3f33f7cfc03c4c3c00c3c3033f3cfd
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1730t⟩
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  decide +kernel
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 14119996677
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3ff00bc3ef0fccfdf0c40f133f0030f0c0c3cf3f3cfd
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 14123196677
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffc02f0fbc3f33f7cfc03c4c3c00c3c3033f3cfd
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 14132796677
noncomputable def c1733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc02f0f8c3f33f00f100c3c3030f0cfd
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1733t⟩
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  decide +kernel
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 14135996677
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc02f0f8c3f33f00f100c3c3030f0cfd
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 14142396677
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3f00f133f7c3c00c3c3030f0cfc
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8c3ff0ffcff
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 15387068677
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3fc038c02f00803f3337c3103c4c3c00c3c3030c7ccd
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 15419068677
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7c3c00c3c3030f3c31
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cff03ef008cc2f308c3f
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 15361492677
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7f3cf0c40f1f0f033c00c3c3030f0f3c
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f330bcc23337ccdf008c3f
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 15364708677
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf133f3cfcf0c70f030f3c3000c303003c3c3c
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f0c38f0efc3bccdf00bff10fc4ff13337c0e
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 15367908677
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffc38c3fcc3bc020c38f0e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 15380708677
noncomputable def c1741tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c3ff000c3c30fcc003c
noncomputable def c1741tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c7cf1ffc4f31fff0c31f0c7f31
noncomputable def c1741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1741tll c1741tlr
noncomputable def c1741trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0efc0bcc2ff0bc023f37fcd3008f02
noncomputable def c1741trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfffce3c3bf0ef33803f
noncomputable def c1741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1741trl c1741trr
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1741t⟩
theorem c1741tll_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tll.values = true := by
  decide +kernel
theorem c1741tlr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tlr.values = true := by
  decide +kernel
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1741tll c1741tlr (by decide +kernel) c1741tll_closed c1741tlr_closed
theorem c1741trl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741trl.values = true := by
  decide +kernel
theorem c1741trr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741trr.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1741trl c1741trr (by decide +kernel) c1741trl_closed c1741trr_closed
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 15399908677
noncomputable def c1742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fff3e30fc33ef337c023cfbcf103c4cf1f0f0030f0c0c3cf0c4ccd
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1742t⟩
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  decide +kernel
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 15403108677
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334cf1f3c4ccdf0f3c3100c3c3030f00f1
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3cfbf3e330bcc20cf8c3f
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 15412708677
noncomputable def c1744tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1744tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fcc40f1f3c7ffc33f3cfc3ff3c31
noncomputable def c1744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1744tll c1744tlr
noncomputable def c1744trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efc0bcc2ff0bfcd3337ccd3f37c02
noncomputable def c1744trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cffcfe0cf8f3efcfbffe
noncomputable def c1744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1744trl c1744trr
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1744t⟩
theorem c1744tll_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tll.values = true := by
  decide +kernel
theorem c1744tlr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tlr.values = true := by
  decide +kernel
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1744tll c1744tlr (by decide +kernel) c1744tll_closed c1744tlr_closed
theorem c1744trl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744trl.values = true := by
  decide +kernel
theorem c1744trr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744trr.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1744trl c1744trr (by decide +kernel) c1744trl_closed c1744trr_closed
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 15361516677
noncomputable def c1745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ff337c02f0ffcf103c4cf1f0f0030f0c0c3cf0c4ccd
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1745t⟩
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  decide +kernel
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 15374372677
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313ff3ffc30c43fc00c3c3030f33fc
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff33b03f30ffc02c3c4cfdf3f4cce
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 15406372677
noncomputable def c1747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3ff008cfdf3f4cfef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1747t⟩
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  decide +kernel
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 15406380677
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff4f3fd3c3f40ff1fc0f7f0fdfc0c43ffc3c0c4303c000c3f0300cff000f1
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3ffffffff03f3fff8303ffc3fcf0023c3f8fffd03ff43ffdffff4f3fe
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 15364788677
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c70fcf0c40f130f3c3c00c3030f0c00fc
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcfceff38c3f30383ce33f7cfdf00b3ce
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 15367988677
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f7c0fd3cfc400f10cfc7f3f1f00c4f0fcfc3f3f030000c330300c0f0f031
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfff3ce0c0fc3f3f0cf3bf3c2fc03833c2fc3f4f0023cf08f3ce
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 15374388677
noncomputable def c1751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf00b0f130f4cfd30c7c3100c3c3030f00f1
noncomputable def c1751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3ff0fc0ff3f3bfcec3383cecf3803f
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1751t⟩
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  decide +kernel
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 15380788677
noncomputable def c1752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c1752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff133c7cf13fc7f31f3f3ffcf0c40f1
noncomputable def c1752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1752tll c1752tlr
noncomputable def c1752trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bcc23f0bfc2f00bf02f3f4ffdfff4cc2
noncomputable def c1752trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfffcef3383ce3f38c3f
noncomputable def c1752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1752trl c1752trr
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1752t⟩
theorem c1752tll_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tll.values = true := by
  decide +kernel
theorem c1752tlr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tlr.values = true := by
  decide +kernel
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1752tll c1752tlr (by decide +kernel) c1752tll_closed c1752tlr_closed
theorem c1752trl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752trl.values = true := by
  decide +kernel
theorem c1752trr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752trr.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1752trl c1752trr (by decide +kernel) c1752trl_closed c1752trr_closed
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 15390388677
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc4f0fd003c433f13cfc7f0fc3c0c4303c000c3f0303c3f3f031
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcffff3ffc0fc0f3f0fcfff3ce0c0fc33ce3c00bf00e3cf38f03f
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 15396788677
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffffe30fc3fef00bc3e3ff8cfdf0c40f133f0030f0c0c3cf3f3cfd
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 15399988677
noncomputable def c1755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcffef0083fefff80f133f4c3c00c3c30f0c7cfd
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1755t⟩
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  decide +kernel
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 15403188677
noncomputable def c1756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffffe30fc3fe33fbcfe3ffbc0233f7cfdf0c4030f0c0c3c03c7c3e
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1756t⟩
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  decide +kernel
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 15406388677
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f0f4cfdf3f7c3100c3c3030f00f1
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ff8c3f
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 15412788677
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffc30f0cfc00c3c300fc3cfc
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc3fe3ffbffef0f8cfe33f7cfdf00bcfe
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 15361596677
noncomputable def c1759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ff008c3f0ffc0f133f4c3c00c3c30f0c7cfd
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1759t⟩
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  decide +kernel
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 18049492677
noncomputable def c1760tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6c14abd0015b052af4000042f8794001aa52af40056a94abd0000a0001230002aaf848c00000000601b4280001800000abe06000002af8794
noncomputable def c1760tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x368a529574002a957c350001055f0d40028e17c3500017c0ca04ada0003815015a01c2f40ada00002810000000ca040002957c35
noncomputable def c1760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1759554512) c1760tll c1760tlr
noncomputable def c1760trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f055e588054a957962001ea55e588054c1579622b6838295740da007055d03690529574ada414a55d036838295740548000302
noncomputable def c1760trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a385e92c056a957a4b001b055e92c056c157a4b0000abc9afc00042f26bf015a000286c00280066a7000aabc9a9c006a957a4b
noncomputable def c1760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2028042594) c1760trl c1760trr
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745756992861) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x157c0e1782aea55c0380e0a8294a5280018000), (unpackWindows 5 3 5 0x15b4015a00340028000), c1760t⟩
theorem c1760tll_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tll.values = true := by
  decide +kernel
theorem c1760tlr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tlr.values = true := by
  decide +kernel
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1759554512) c1760tll c1760tlr (by decide +kernel) c1760tll_closed c1760tlr_closed
theorem c1760trl_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760trl.values = true := by
  decide +kernel
theorem c1760trr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760trr.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2028042594) c1760trl c1760trr (by decide +kernel) c1760trl_closed c1760trr_closed
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745756992861) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 18049508677
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0ff303f0f0fcf3033cc08f0030c0ffc0cd003c7c0f1cc0f00030cc0c0303cf00c4f002
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 18049516677
noncomputable def c1762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fff0330ff303f00c3033c0f0cdc3c40cdc0c403030c0c3c03c7c02
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1762t⟩
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  decide +kernel
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 18049588677
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc3f3f3cf08f0033cf0c00f1f03f4303c000c33030f00c4f002
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 18049596677
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fffc330ff3c3f00c3c33f0f0fdc3c40fdc0c403030c0c3c03c7c02
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 18369492677
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff008c03f00c00d3034c3c00c003c03c4c02
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 18452644677
noncomputable def c1766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f3038c03f00cc02f008c3c00c003c03c400e
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1766t⟩
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  decide +kernel
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 18484644677
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0f100c0c3c03f3c02
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 18625492677
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337f3c03c4ccdf0f033c00c3c3030f0f3c
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33cfcf3330bcc2f0ccc3f
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 18625516677
noncomputable def c1769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f33cfcf3f0ffc023337ccdf0f0030f0c0c3c03c7c33
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1769t⟩
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  decide +kernel
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 18625596677
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcfff008cfdf3f4c3c00c3c3003c7c33
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 18689492677
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3337f3cf0c40f1f0f033c00c3c3030f0f3c
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff0cccf3f008cc2f30bcf3
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 18689516677
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d3337c3100c3c3030f00f1
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 18689596677
noncomputable def c1773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff30ffc3ff3ffc0233f7cfdf0c4030f0c0c3c03c7c33
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1773t⟩
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  decide +kernel
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 18955044677
noncomputable def c1774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30ccc0ef03bc33c00bcfc03c40fc00c0c3c33f3c02
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1774t⟩
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  decide +kernel
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 18971044677
noncomputable def c1775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ccc3ff03800e303803300080f10fc4c3c00c00f033f3c02
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1775t⟩
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  decide +kernel
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 19003044677
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2ff0bf020fc7c02f308cfc3ff0c3c00c00f03cf00f1
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf30ccff33ffccffefffbcfefcf8cfe0ffbc33
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 19009492677
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc08cc20f34fcdf008f3c03c4c3c00c03300cf0ccd
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcff3ffccc3ffccccf33f0bfc2f0cfcf3
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 19009516677
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf308fcdf00bf0203c4ccd00c0c3c3cf03cd
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cffff330fc33f33cfcf3f0cc333fcccff3
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 19009596677
noncomputable def c1779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0cfcfdf0080f100c0c3c33f4c3f
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1779t⟩
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  decide +kernel
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 19092644677
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0bfc2fc08cc2f308f3c03c4c3c00c03300cf3c02
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcff3ffccc3ffccccf30f38fcef0cfcf3
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 19124644677
noncomputable def c1781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccfef0cc0f100c0c3c0ff3c02
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1781t⟩
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  decide +kernel
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 20484644677
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff038c3ff008cf1f3c4c0ef3f00fc33f0c3c00c3030f0f00f1
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 20487868677
noncomputable def c1783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f0038c0ec3370f10337c02c0c70fc00c4c3c00c0c3003f00f1
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1783t⟩
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  decide +kernel
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 20487876677
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f133f3cfcc0c4c3c03f00f000c0c30c3c30fc
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc0ef03803f03370cdcfc4ff1ffc7c02
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 20487908677
noncomputable def c1785tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x136980718b86da601c62e00003a8b6944da6000e2e1b6980038b8000a0001230002ba8b48c00000000601b6980001800000ea2c60000000cb694
noncomputable def c1785tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9b0e3174d036c38c5d340db000374d2a6c01c5d340db007174d0000000ca0400051632816da638c62e1369c6318b86da718c62e00db0000999
noncomputable def c1785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1334004881592) c1785tll c1785tlr
noncomputable def c1785trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x548dd4b2e001a3752cb80db462e9d101520000c080068006b2e2a6c38ba7440db0e2e9d1036d18c5d34a9b006e9d1036c01ba744a9b462e9d1
noncomputable def c1785trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x117516dc00280065a7000b175169c0000dd45b7001a38ba968054c62ea5a001b1752cb8006806ea5a015238ba968006c62ea5a
noncomputable def c1785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22756018990) c1785trl c1785trr
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728875865933) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8ba837523188e3100e318b8717006e751600180018000), (unpackWindows 6 3 5 0xdb1536001a02a40028000), c1785t⟩
theorem c1785tll_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tll.values = true := by
  decide +kernel
theorem c1785tlr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlr.values = true := by
  decide +kernel
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1334004881592) c1785tll c1785tlr (by decide +kernel) c1785tll_closed c1785tlr_closed
theorem c1785trl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trl.values = true := by
  decide +kernel
theorem c1785trr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trr.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22756018990) c1785trl c1785trr (by decide +kernel) c1785trl_closed c1785trr_closed
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728875865933) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 20487956677
noncomputable def c1786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e30ff0fdc3c40fdf00b0fcc0c4c3c00c0c3003f00f1
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1786t⟩
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  decide +kernel
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 20487988677
noncomputable def c1787tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2a715000039c4000051c6cd48c00000000cd794000001c6cd1800000000000180acd450000018003f1500000180000050000048c
noncomputable def c1787tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1f800000a99000008d9a3281c566a00003895c566a00000281015381c6cd7d44e1f81c6cd7d47e1f81c6cd7d40000000003281
noncomputable def c1787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3447059147405764) c1787tll c1787tlr
noncomputable def c1787trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7e2b300071b2a7e2b30000050e4e2b300071b2a000a9000003020153800071ad94e1f800071ad97e1f800071ad94e2b30000050e
noncomputable def c1787trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xc3f1500e366cf0000000e366bf2a71500e366cf0000f00071b62000a900e36c362a70f00e36c36c3f0f00e36c3600005000066a7
noncomputable def c1787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 64424537142) c1787trl c1787trr
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2164663531733) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0xe36000711c6cd000060000300000), (unpackWindows 15 4 5 0x7e1f84e1f8001f801538c3f152a7157e2b34e2b3c3f0f2a70f0000fc566a000a90000500000), c1787t⟩
theorem c1787tll_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tll.values = true := by
  decide +kernel
theorem c1787tlr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tlr.values = true := by
  decide +kernel
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3447059147405764) c1787tll c1787tlr (by decide +kernel) c1787tll_closed c1787tlr_closed
theorem c1787trl_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787trl.values = true := by
  decide +kernel
theorem c1787trr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787trr.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 64424537142) c1787trl c1787trr (by decide +kernel) c1787trl_closed c1787trr_closed
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2164663531733) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 20555044677
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf133f3cfc03c7c3c00c303030f00fc
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330ffc0ec00bc023038c03
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 20683044677
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff008c0e300c0f100c0c3c03f3002
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 20747044677
noncomputable def c1790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0330fc003f008c0ec00c0f1c3c40fc00c0c3cc3f3002
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1790t⟩
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  decide +kernel
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 20875044677
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4cfcf3f00f130f3c3c00c00f000f00fc
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff00c03f30ffc0e300bc023038c03
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 21003044677
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3f0038c0e000c002c0080fc00c0c3c03c7c02
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 21067044677
noncomputable def c1793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7cfc03c40fc00c00f030f0cfc
noncomputable def c1793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc03f008c0ef03bc03
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1793t⟩
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793tl.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793tr.values = true := by
  decide +kernel
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 21323044677
noncomputable def c1794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff008c0e30cc0f100c0c3c03f3002
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  decide +kernel
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 21387044677
noncomputable def c1795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30ccc0ef03bc33c00bcfc03c40fc00c0c3c33f3c02
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1795t⟩
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  decide +kernel
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 21515044677
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff008c0e30cc0f100c0c3c03f3002
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 21643044677
noncomputable def c1797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc080c2f008302cc080f10008f3c00c0c3c03f3002
noncomputable def c1797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f30cc3333cccf0e0338c0ef30800e0c38033
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1797t⟩
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tl.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tr.values = true := by
  decide +kernel
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 21707044677
noncomputable def c1798tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281000b18ad23000000cb694000118ada50002800048c000000006000003a2b180000118ac600002ba2b48c
noncomputable def c1798tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2529000073a001ae8c68b8054c631a2e001b18c68b805481d1a2e01520000c080da000071a001a001a8b8054ba31a2e
noncomputable def c1798tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72757889) c1798tlll c1798tllr
noncomputable def c1798tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x134901d19462a68003a51a52901d1946a4a40746519349000e9464d240001cea529000e946a4a4003a519b49000e946
noncomputable def c1798tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x252946319466d24e8c6518a9a3a319460368e8c651a9293a319462a6807465180da01d194694a4e8c65193493a31946
noncomputable def c1798tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1875023567174) c1798tlrl c1798tlrr
noncomputable def c1798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828504401722) c1798tll c1798tlr
noncomputable def c1798trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x46315b7000ae8c569c002c6315a7000007456dc0da46319464d2518c6519b4946319462a6918c651800280065a7
noncomputable def c1798trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa9a01d18cba4a4074632d34901d18cb6d24074632ca9a000e8cba4a4003a32d349000e8cb6d24003a32e52901d18cb
noncomputable def c1798trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553626552523) c1798trll c1798trlr
noncomputable def c1798trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x134946318cb0368e8c632e52946318cba4a518c632db493a318cb94a4e8c632e9293a318cb4d24e8c632ca9a3a318cb
noncomputable def c1798trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1b18c634c006ba318d3015318c634c05481d18d32a6918c632c0da46318cb001a003a34c054ba318d3
noncomputable def c1798trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1875095263435) c1798trrl c1798trrr
noncomputable def c1798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58520836299) c1798trl c1798trr
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828578003270) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8c62e8c40e8800e8c56e8ac0030000), (unpackWindows 10 3 5 0xda15346d249a4a9294a52001a02a40028000), c1798t⟩
theorem c1798tlll_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tlll.values = true := by
  decide +kernel
theorem c1798tllr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tllr.values = true := by
  decide +kernel
theorem c1798tll_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72757889) c1798tlll c1798tllr (by decide +kernel) c1798tlll_closed c1798tllr_closed
theorem c1798tlrl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tlrl.values = true := by
  decide +kernel
theorem c1798tlrr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tlrr.values = true := by
  decide +kernel
theorem c1798tlr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1875023567174) c1798tlrl c1798tlrr (by decide +kernel) c1798tlrl_closed c1798tlrr_closed
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828504401722) c1798tll c1798tlr (by decide +kernel) c1798tll_closed c1798tlr_closed
theorem c1798trll_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trll.values = true := by
  decide +kernel
theorem c1798trlr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trlr.values = true := by
  decide +kernel
theorem c1798trl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553626552523) c1798trll c1798trlr (by decide +kernel) c1798trll_closed c1798trlr_closed
theorem c1798trrl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trrl.values = true := by
  decide +kernel
theorem c1798trrr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trrr.values = true := by
  decide +kernel
theorem c1798trr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1875095263435) c1798trrl c1798trrr (by decide +kernel) c1798trrl_closed c1798trrr_closed
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58520836299) c1798trl c1798trr (by decide +kernel) c1798trl_closed c1798trr_closed
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828578003270) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 20558244677
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc02303b003c3f00f100c0c3c03f30f1
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 20686244677
noncomputable def c1800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc3ff008c0e000c0f1c3c40fc00c0c3cc3f0002
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1800t⟩
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  decide +kernel
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 20750244677
noncomputable def c1801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300330ffc023038003c3f00f100c0c3c03f30f1
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1801t⟩
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  decide +kernel
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 21006244677
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30ffc0ef008c0ec00c3f1f3f00f103f003003c0c3c33f0c02
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 21070244677
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7cfc03c40fc00c00f030f0cfc
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc03303bc0ec00fc03
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 21390244677
noncomputable def c1804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330ff033303bc0e30cf0f1f3f00f1c3f003030f00fc33f3c02
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1804t⟩
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  decide +kernel
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 21582244677
noncomputable def c1805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fc0ccc3f303bcf1f00bc0e03c4cfcf3f3c3c00c0c3c03f0cf1
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1805t⟩
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  decide +kernel
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 21646244677
noncomputable def c1806tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1033f03cfc003c400fc000c00cf00c0f030fc
noncomputable def c1806tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c038ffc20c038f3c20c308f0c20cf083fc2
noncomputable def c1806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1806tll c1806tlr
noncomputable def c1806trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3303cfc0f3333ccc0333cc383f0e3fc3bc033
noncomputable def c1806trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc333f03cfc303ff0fcccff3f3fcc033f
noncomputable def c1806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1806trl c1806trr
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1806t⟩
theorem c1806tll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tll.values = true := by
  decide +kernel
theorem c1806tlr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlr.values = true := by
  decide +kernel
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1806tll c1806tlr (by decide +kernel) c1806tll_closed c1806tlr_closed
theorem c1806trl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trl.values = true := by
  decide +kernel
theorem c1806trr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trr.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1806trl c1806trr (by decide +kernel) c1806trl_closed c1806trr_closed
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 20500644677
noncomputable def c1807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f3038c02f00bc0e03c40fc33f003c00c00f030f03f1
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1807t⟩
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  decide +kernel
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 20571044677
noncomputable def c1808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e303800303c400200c0c3c03f3c02
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1808t⟩
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  decide +kernel
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 20699044677
noncomputable def c1809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e303800303c400200c0c3c03f3c02
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1809t⟩
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  decide +kernel
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 20763044677
noncomputable def c1810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e303800303c400200c0c3c03f3c02
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1810t⟩
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  decide +kernel
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 20891044677
noncomputable def c1811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e303800303c400200c0c3c03f3c02
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1811t⟩
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  decide +kernel
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 21019044677
noncomputable def c1812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e303800303c400200c0c3c03f3c02
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1812t⟩
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  decide +kernel
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 21083044677
noncomputable def c1813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e303800303c400200c0c3c03f3c02
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1813t⟩
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  decide +kernel
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 21339044677
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc03300fcc0ef00800ef03800203c43f103f003003c0c3c33f0c02
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 21403044677
noncomputable def c1815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330fc033303bc0e30cfc0203c400233f003030f00fcf3f000e
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1815t⟩
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  decide +kernel
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 21531044677
noncomputable def c1816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc3f303bc02003bc0e0fc4cfc03c4c3c00c00f003f0002
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1816t⟩
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  decide +kernel
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 21595044677
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e303803303c400200c0c3c03f3c02
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 21659044677
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc08002f0080fc00c0c3c3cf00f1
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33330fcf0ef30800e3038033
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 21723044677
noncomputable def c1819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccc3f303803303cc002f0080fc00c0c3c03c400e
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1819t⟩
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  decide +kernel
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 20510244677
noncomputable def c1820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff008c0ef038cfc03c4c3c00c00f003f03f1
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  decide +kernel
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 20516716677
noncomputable def c1821tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c1821tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc4ffc03f0cfcf3f3ffc
noncomputable def c1821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1821tll c1821tlr
noncomputable def c1821trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbfc230fbf023f37fcdf00bcc2
noncomputable def c1821trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ffcfbcfefffbc3f
noncomputable def c1821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1821trl c1821trr
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1821t⟩
theorem c1821tll_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tll.values = true := by
  decide +kernel
theorem c1821tlr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tlr.values = true := by
  decide +kernel
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1821tll c1821tlr (by decide +kernel) c1821tll_closed c1821tlr_closed
theorem c1821trl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821trl.values = true := by
  decide +kernel
theorem c1821trr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821trr.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1821trl c1821trr (by decide +kernel) c1821trl_closed c1821trr_closed
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 20516788677
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7cfc03c40fc00c3c3030f0cfc
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffe30fc3fef008c3ef0f8ffe
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 20516796677
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ffcf3f03fcfff3c3c03f03f000c3c3030f0cfc
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ffff8c3f0ffccfef3f8c3ef3f7c02f0f8ffe
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 20519868677
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3133f3cfc30c40fc00c3c3030f30fc
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30fbc3e30ffc02c3c4ccdf33703e
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 20519876677
noncomputable def c1825tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xa9003ebae0000a907febae000005fad6b4d400000fad6bac80000502d6b4d4000110016bae000005ffd6bab00000002d6bab00000507d6bab0000050000048c0000000000180047b70000018000000000cf8940023d0000bac8
noncomputable def c1825tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x153d07febd2d0153dfffebd2d0153d0000bd2d0000507d7562500005ffd756250153d003ebd2d00000fad759150000000003281000005ad752810153d07fffae80153d0001fae80153d003ffae80153dfffffae80023d00000b99
noncomputable def c1825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 730144357088) c1825tll c1825tlr
noncomputable def c1825trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x2a7ba00000faf2a7ba0001ffaf047b20000058f000a9ffd6beae0001100006ebe00005000067a7000a90016beae000a9ffff5c75000a900000302000a9003f5c750023d0000395d0001100175c75000a907ff5c75000a907d6beae
noncomputable def c1825trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x153807fff5d701538fffff5d7015380001f5d7000ac07feb5d7000acfffeb5d701538003ff5d70001207d6b5d700012ffd6b5d7002380000b5d72a7ba07ffffaf2a7baffffffaf0000c0016b5d7000ac003eb5d7
noncomputable def c1825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 747367263371183) c1825trl c1825trr
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 47666757) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0xfffff07fff003ff0001ffffeb07feb003ebffd6b07d6bfad6b02d6b0016b0000b0000600000), (unpackWindows 6 4 5 0x23d0153d00011000a90000500000), c1825t⟩
theorem c1825tll_closed : every (GhostNGram.checkLocal c1825M c1825S 3) c1825tll.values = true := by
  decide +kernel
theorem c1825tlr_closed : every (GhostNGram.checkLocal c1825M c1825S 3) c1825tlr.values = true := by
  decide +kernel
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 3) c1825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 730144357088) c1825tll c1825tlr (by decide +kernel) c1825tll_closed c1825tlr_closed
theorem c1825trl_closed : every (GhostNGram.checkLocal c1825M c1825S 3) c1825trl.values = true := by
  decide +kernel
theorem c1825trr_closed : every (GhostNGram.checkLocal c1825M c1825S 3) c1825trr.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 3) c1825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 747367263371183) c1825trl c1825trr (by decide +kernel) c1825trl_closed c1825trr_closed
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 3) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 47666757) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 20519908677
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7cfcf0c40f1f0f00fc00c3c3030f0cfc
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcf3efcf8c3f30fbc3e3337ccdf00833e
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 20519916677
noncomputable def c1827tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1827tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c3133f3cfc3ff3f31
noncomputable def c1827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1827tll c1827tlr
noncomputable def c1827trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbf02f30bfc23f37fcdfc34ccdf337c02
noncomputable def c1827trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe3cfbf3ef3f8c3f
noncomputable def c1827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1827trl c1827trr
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1827t⟩
theorem c1827tll_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tll.values = true := by
  decide +kernel
theorem c1827tlr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tlr.values = true := by
  decide +kernel
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1827tll c1827tlr (by decide +kernel) c1827tll_closed c1827tlr_closed
theorem c1827trl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827trl.values = true := by
  decide +kernel
theorem c1827trr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827trr.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1827trl c1827trr (by decide +kernel) c1827trl_closed c1827trr_closed
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 20519956677
noncomputable def c1828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0f8c3ff008cfdf3f4c3ef0c4cfcf3f0c3c00c3c3003f00f1
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1828t⟩
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  decide +kernel
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 20519988677
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf3f3c3103c40fc00c3c3030f0cfc
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffe30fc3fef008c3ef0f8ffe
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 20519996677
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd0fc7c3df0c4ffcfff00f1f3f00fc33f03f000c3c3030f03fc
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcff3ff8cfef3f8c3efff7c02f0fbffe
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 20523044677
noncomputable def c1831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff008c3e03f003030f00f1
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1831t⟩
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  decide +kernel
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 20590244677
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fcc3ef3c7c02f0f80f133f3cfcf0f0030c0c0c3c03f0cf1
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 20718244677
noncomputable def c1833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f300cc3ef0fbc03c00bcfc03c40fc00c0c3c33f3c02
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1833t⟩
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  decide +kernel
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 20782244677
noncomputable def c1834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fc00330fbc3ec00f0f1f3f00f1c3f003030f00fc33f3c02
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1834t⟩
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  decide +kernel
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 20910244677
noncomputable def c1835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0f100c0c3c03f3c02
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1835t⟩
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  decide +kernel
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 21038244677
noncomputable def c1836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0f100c0c3c03f3c02
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1836t⟩
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  decide +kernel
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 21102244677
noncomputable def c1837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0f100c0c3c03f3c02
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1837t⟩
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  decide +kernel
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 21358244677
noncomputable def c1838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef0cfcfc03c40fc00c0c3c33f3c02
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1838t⟩
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  decide +kernel
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 21422244677
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef0cfcfc03c40fc00c0c3c33f3c02
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 21550244677
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef0cfcfc03c40fc00c0c3c33f3c02
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 21678244677
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3fbc3e33fbc33f00bcfc03c40fc00c0c3c33f0c3e
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 21742244677
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c0c3c03f3cfc
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffcfe30fbc3e33fbc33
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 20532644677
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff008c3e03f003030f00f1
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 20603044677
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008ffc03c43f130f00fc00c00f00fc0cfc
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcffefff830333fbcfe30fbc3e03f83fe
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 20667044677
noncomputable def c1845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c43f1f008cfc00c0c3c03f0ffc
noncomputable def c1845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3ffbffe0c0fcfef0f80fe33f83fe
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1845t⟩
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  decide +kernel
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 20731044677
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30330fc3c230f80fe03c7c0200c0c3c03f00c2
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 20795044677
noncomputable def c1847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbc0203c43f10f080fc33f03f000c00f030f0ffc
noncomputable def c1847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0f0c03f30ffffe0c0c3fe33fbcfe3ff80c3
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1847t⟩
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tl.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tr.values = true := by
  decide +kernel
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 20923044677
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc30330fcf3eff08c3e03fbcc2f00bf0203f003030f0f3c03c43c2
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 21051044677
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2000bc02fc080fc00c0c3c3cf00f1
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc30330fc0feff08c3e3cf8003
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 21115044677
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30bc02fc080fc00c0c3c3cf00f1
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc30330fc0feff08c3e3cf8003
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 21307044677
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1f00bffc03c4cf103f0cfc00c0c3cf0f3cfc
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcffefff833333fbcfe30fbc3e03f83fe
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 21371044677
noncomputable def c1852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc2f3083c2fc083f1f008cc23ff00fc33f0c3c00c00f03cf00f1
noncomputable def c1852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3f0cccffefff8c3ff3f80fe33f8f3e30fbc3efcf83fe
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1852t⟩
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tl.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tr.values = true := by
  decide +kernel
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 21435044677
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03fbc020f08c3e33f0ffc00c0c3c03f00f1
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff330ffc3ffff8333f3f83fe3ff8cf3
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 21563044677
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc20f0bc0203c43f1fc080fc33f0c3c00c00f03cf0ffc
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffffe0ff8ffe0ccc0fe33f8f3e30fbc3efcfbcfe
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 21627044677
noncomputable def c1855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc33330fcf3eff08c3e03fbcc2f00bf0203f003030f0f3c03c43c2
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1855t⟩
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  decide +kernel
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 21691044677
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30bc02fc080fc00c0c3c3cf00f1
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33330fcf3e0f0bfc230f80fe
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 21755044677
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2f00bf02f3080fc00c0c3c3cf00f1
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3f330fc33330f8f3e03f80f3
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 20542244677
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008ffc03c43f103f0cfc00c03f030f03fc
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff3ffbffef0f8cfef3f8c3f
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 21761492677
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffc02fc0bcc23cf00f100c033030f00cd
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 21825508677
noncomputable def c1860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcc20c0bf02000c0f10334c3c00c03303cf3c02
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1860t⟩
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  decide +kernel
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 21889508677
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fff0800330fff020f37c020c0bcc2
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 21953508677
noncomputable def c1862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcc20c0bf02000c0cd0008f3c00c0c3c03c7c02
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1862t⟩
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  decide +kernel
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 22017508677
noncomputable def c1863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfc0c3000c30300fff02f00830203c403030f0f3c0337cc2
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1863t⟩
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  decide +kernel
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 22145508677
noncomputable def c1864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffc0bcc2000c0cdf008f3c00c0c3c03c4302
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1864t⟩
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  decide +kernel
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 22209508677
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f000cc3ffc0bc020c0bcc203c4f3c00c4f3000c0c3030f00cd
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 22273508677
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcc20c0bf02000c0cd0008f3c00c0c3c03c7c02
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 22337508677
noncomputable def c1867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffc0bcc2000c0cdf008f3c00c0c3c03c4302
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1867t⟩
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  decide +kernel
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 22465508677
noncomputable def c1868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff308302fc080330334f3c03c4f3000c0c3030f3c02
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1868t⟩
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  decide +kernel
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 22593508677
noncomputable def c1869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00fcc3ff308f02fc08033f0080cd3008f3c00c0c3c03c4302
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1869t⟩
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  decide +kernel
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 22849508677
noncomputable def c1870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffc0bcc200cc0cdf008f3c00c0c3c03c4302
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1870t⟩
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  decide +kernel
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 22913508677
noncomputable def c1871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f00cc0c2f3083330c080cdf008f3c00c0c3c03c7f02
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1871t⟩
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  decide +kernel
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 22977508677
noncomputable def c1872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f00cfcc2ff080f30c080cdf008f3c00c0c3c03c7f02
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1872t⟩
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  decide +kernel
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
