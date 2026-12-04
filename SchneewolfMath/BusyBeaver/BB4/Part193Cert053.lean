import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c5641M : Machine 4 := unpackMachine4 21790663497
noncomputable def c5641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd3cf4c3df0f7f3df3c7f3103c4ffc00c0cfcf0c7ff1
noncomputable def c5641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3ff0fc33ffcffcce3f383f23ff7ffd333bfce
noncomputable def c5641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5641tl c5641tr
noncomputable def c5641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5641t⟩
theorem c5641tl_closed : every (GhostNGram.checkLocal c5641M c5641S 1) c5641tl.values = true := by
  decide +kernel
theorem c5641tr_closed : every (GhostNGram.checkLocal c5641M c5641S 1) c5641tr.values = true := by
  decide +kernel
theorem c5641t_closed : every (GhostNGram.checkLocal c5641M c5641S 1) c5641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5641tl c5641tr (by decide +kernel) c5641tl_closed c5641tr_closed
noncomputable def c5641 : VerifiedNonhalting4 := ⟨c5641M,
  GhostNGram.check_neverHalts c5641M c5641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5641t_closed)⟩
noncomputable def c5642M : Machine 4 := unpackMachine4 21800263497
noncomputable def c5642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ffcfd0fc8cfe03c7c3d00c0cfcf0c4cfd
noncomputable def c5642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5642t⟩
theorem c5642t_closed : every (GhostNGram.checkLocal c5642M c5642S 1) c5642t.values = true := by
  decide +kernel
noncomputable def c5642 : VerifiedNonhalting4 := ⟨c5642M,
  GhostNGram.check_neverHalts c5642M c5642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5642t_closed)⟩
noncomputable def c5643M : Machine 4 := unpackMachine4 21803463497
noncomputable def c5643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0fbc320fc8cfe33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c5643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5643t⟩
theorem c5643t_closed : every (GhostNGram.checkLocal c5643M c5643S 1) c5643t.values = true := by
  decide +kernel
noncomputable def c5643 : VerifiedNonhalting4 := ⟨c5643M,
  GhostNGram.check_neverHalts c5643M c5643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5643t_closed)⟩
noncomputable def c5644M : Machine 4 := unpackMachine4 21806663497
noncomputable def c5644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ffcfd0fc8cfe03c7c3d00c0cfcf0c4cfd
noncomputable def c5644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5644t⟩
theorem c5644t_closed : every (GhostNGram.checkLocal c5644M c5644S 1) c5644t.values = true := by
  decide +kernel
noncomputable def c5644 : VerifiedNonhalting4 := ⟨c5644M,
  GhostNGram.check_neverHalts c5644M c5644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5644t_closed)⟩
noncomputable def c5645M : Machine 4 := unpackMachine4 21813063497
noncomputable def c5645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4ffc00c0cfc0ff3ffc
noncomputable def c5645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3fbc3f33fc3f20ff4ffdfff4cfe
noncomputable def c5645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5645tl c5645tr
noncomputable def c5645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5645t⟩
theorem c5645tl_closed : every (GhostNGram.checkLocal c5645M c5645S 1) c5645tl.values = true := by
  decide +kernel
theorem c5645tr_closed : every (GhostNGram.checkLocal c5645M c5645S 1) c5645tr.values = true := by
  decide +kernel
theorem c5645t_closed : every (GhostNGram.checkLocal c5645M c5645S 1) c5645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5645tl c5645tr (by decide +kernel) c5645tl_closed c5645tr_closed
noncomputable def c5645 : VerifiedNonhalting4 := ⟨c5645M,
  GhostNGram.check_neverHalts c5645M c5645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5645t_closed)⟩
noncomputable def c5646M : Machine 4 := unpackMachine4 21816263497
noncomputable def c5646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3f0fc8ffdfff4cfef3f7c3d33f7c3100c0cfc03c43fd
noncomputable def c5646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5646t⟩
theorem c5646t_closed : every (GhostNGram.checkLocal c5646M c5646S 1) c5646t.values = true := by
  decide +kernel
noncomputable def c5646 : VerifiedNonhalting4 := ⟨c5646M,
  GhostNGram.check_neverHalts c5646M c5646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5646t_closed)⟩
noncomputable def c5647M : Machine 4 := unpackMachine4 21819463497
noncomputable def c5647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf0f4cfdf3f7c3100c0cfc3ff00f1
noncomputable def c5647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3fc3fe0fc8cfef3f8ffe
noncomputable def c5647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5647tl c5647tr
noncomputable def c5647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5647t⟩
theorem c5647tl_closed : every (GhostNGram.checkLocal c5647M c5647S 1) c5647tl.values = true := by
  decide +kernel
theorem c5647tr_closed : every (GhostNGram.checkLocal c5647M c5647S 1) c5647tr.values = true := by
  decide +kernel
theorem c5647t_closed : every (GhostNGram.checkLocal c5647M c5647S 1) c5647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5647tl c5647tr (by decide +kernel) c5647tl_closed c5647tr_closed
noncomputable def c5647 : VerifiedNonhalting4 := ⟨c5647M,
  GhostNGram.check_neverHalts c5647M c5647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5647t_closed)⟩
noncomputable def c5648M : Machine 4 := unpackMachine4 21822663497
noncomputable def c5648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfdf0c40f100c0cfc3ff03f1
noncomputable def c5648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfefff43f233fbc3f
noncomputable def c5648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5648tl c5648tr
noncomputable def c5648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5648t⟩
theorem c5648tl_closed : every (GhostNGram.checkLocal c5648M c5648S 1) c5648tl.values = true := by
  decide +kernel
theorem c5648tr_closed : every (GhostNGram.checkLocal c5648M c5648S 1) c5648tr.values = true := by
  decide +kernel
theorem c5648t_closed : every (GhostNGram.checkLocal c5648M c5648S 1) c5648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5648tl c5648tr (by decide +kernel) c5648tl_closed c5648tr_closed
noncomputable def c5648 : VerifiedNonhalting4 := ⟨c5648M,
  GhostNGram.check_neverHalts c5648M c5648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5648t_closed)⟩
noncomputable def c5649M : Machine 4 := unpackMachine4 21765071497
noncomputable def c5649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f7cf1c3c4cf103f4cfcf3f00fc00c3030c3f00f1
noncomputable def c5649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3fcf38fceff38c0ef038ff20fcb3f2ffc83ce
noncomputable def c5649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5649tl c5649tr
noncomputable def c5649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5649t⟩
theorem c5649tl_closed : every (GhostNGram.checkLocal c5649M c5649S 1) c5649tl.values = true := by
  decide +kernel
theorem c5649tr_closed : every (GhostNGram.checkLocal c5649M c5649S 1) c5649tr.values = true := by
  decide +kernel
theorem c5649t_closed : every (GhostNGram.checkLocal c5649M c5649S 1) c5649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5649tl c5649tr (by decide +kernel) c5649tl_closed c5649tr_closed
noncomputable def c5649 : VerifiedNonhalting4 := ⟨c5649M,
  GhostNGram.check_neverHalts c5649M c5649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5649t_closed)⟩
noncomputable def c5650M : Machine 4 := unpackMachine4 21771471497
noncomputable def c5650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c5650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc0ef038ff2c0c83f2cfcbff2
noncomputable def c5650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5650tl c5650tr
noncomputable def c5650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5650t⟩
theorem c5650tl_closed : every (GhostNGram.checkLocal c5650M c5650S 1) c5650tl.values = true := by
  decide +kernel
theorem c5650tr_closed : every (GhostNGram.checkLocal c5650M c5650S 1) c5650tr.values = true := by
  decide +kernel
theorem c5650t_closed : every (GhostNGram.checkLocal c5650M c5650S 1) c5650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5650tl c5650tr (by decide +kernel) c5650tl_closed c5650tr_closed
noncomputable def c5650 : VerifiedNonhalting4 := ⟨c5650M,
  GhostNGram.check_neverHalts c5650M c5650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5650t_closed)⟩
noncomputable def c5651M : Machine 4 := unpackMachine4 21784271497
noncomputable def c5651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bc3ff3f7c320fc8c3df0f4cfc00c3c3003c4cfd
noncomputable def c5651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5651t⟩
theorem c5651t_closed : every (GhostNGram.checkLocal c5651M c5651S 1) c5651t.values = true := by
  decide +kernel
noncomputable def c5651 : VerifiedNonhalting4 := ⟨c5651M,
  GhostNGram.check_neverHalts c5651M c5651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5651t_closed)⟩
noncomputable def c5652M : Machine 4 := unpackMachine4 21787471497
noncomputable def c5652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bc3f0fc800e30380fd33f4cfc00c0c3003c4032
noncomputable def c5652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5652t⟩
theorem c5652t_closed : every (GhostNGram.checkLocal c5652M c5652S 1) c5652t.values = true := by
  decide +kernel
noncomputable def c5652 : VerifiedNonhalting4 := ⟨c5652M,
  GhostNGram.check_neverHalts c5652M c5652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5652t_closed)⟩
noncomputable def c5653M : Machine 4 := unpackMachine4 21790671497
noncomputable def c5653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc0ef03803f03f4cfd00c0cfc03c43f2
noncomputable def c5653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5653t⟩
theorem c5653t_closed : every (GhostNGram.checkLocal c5653M c5653S 1) c5653t.values = true := by
  decide +kernel
noncomputable def c5653 : VerifiedNonhalting4 := ⟨c5653M,
  GhostNGram.check_neverHalts c5653M c5653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5653t_closed)⟩
noncomputable def c5654M : Machine 4 := unpackMachine4 21797071497
noncomputable def c5654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43f2f0f80f100c3c3033f0cfd
noncomputable def c5654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5654t⟩
theorem c5654t_closed : every (GhostNGram.checkLocal c5654M c5654S 1) c5654t.values = true := by
  decide +kernel
noncomputable def c5654 : VerifiedNonhalting4 := ⟨c5654M,
  GhostNGram.check_neverHalts c5654M c5654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5654t_closed)⟩
noncomputable def c5655M : Machine 4 := unpackMachine4 21800271497
noncomputable def c5655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0fbc320fc8cfe33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c5655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5655t⟩
theorem c5655t_closed : every (GhostNGram.checkLocal c5655M c5655S 1) c5655t.values = true := by
  decide +kernel
noncomputable def c5655 : VerifiedNonhalting4 := ⟨c5655M,
  GhostNGram.check_neverHalts c5655M c5655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5655t_closed)⟩
noncomputable def c5656M : Machine 4 := unpackMachine4 21803471497
noncomputable def c5656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc320fcbc3e03c4cfd00c3c3033f3cfd
noncomputable def c5656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5656t⟩
theorem c5656t_closed : every (GhostNGram.checkLocal c5656M c5656S 1) c5656t.values = true := by
  decide +kernel
noncomputable def c5656 : VerifiedNonhalting4 := ⟨c5656M,
  GhostNGram.check_neverHalts c5656M c5656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5656t_closed)⟩
noncomputable def c5657M : Machine 4 := unpackMachine4 21813071497
noncomputable def c5657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fcbc3e03c403033f0cfd
noncomputable def c5657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5657t⟩
theorem c5657t_closed : every (GhostNGram.checkLocal c5657M c5657S 1) c5657t.values = true := by
  decide +kernel
noncomputable def c5657 : VerifiedNonhalting4 := ⟨c5657M,
  GhostNGram.check_neverHalts c5657M c5657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5657t_closed)⟩
noncomputable def c5658M : Machine 4 := unpackMachine4 21816271497
noncomputable def c5658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fcbc3e03c403033f0cfd
noncomputable def c5658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5658t⟩
theorem c5658t_closed : every (GhostNGram.checkLocal c5658M c5658S 1) c5658t.values = true := by
  decide +kernel
noncomputable def c5658 : VerifiedNonhalting4 := ⟨c5658M,
  GhostNGram.check_neverHalts c5658M c5658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5658t_closed)⟩
noncomputable def c5659M : Machine 4 := unpackMachine4 21819471497
noncomputable def c5659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcffef3f83fefffbc3e3ff43f203c403033f0ffc33f4cfe
noncomputable def c5659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5659t⟩
theorem c5659t_closed : every (GhostNGram.checkLocal c5659M c5659S 1) c5659t.values = true := by
  decide +kernel
noncomputable def c5659 : VerifiedNonhalting4 := ⟨c5659M,
  GhostNGram.check_neverHalts c5659M c5659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5659t_closed)⟩
noncomputable def c5660M : Machine 4 := unpackMachine4 21822671497
noncomputable def c5660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83fd3ff43f203c43f100c0cfc3ff0cfd
noncomputable def c5660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff3f8ffefff8cff
noncomputable def c5660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5660tl c5660tr
noncomputable def c5660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5660t⟩
theorem c5660tl_closed : every (GhostNGram.checkLocal c5660M c5660S 1) c5660tl.values = true := by
  decide +kernel
theorem c5660tr_closed : every (GhostNGram.checkLocal c5660M c5660S 1) c5660tr.values = true := by
  decide +kernel
theorem c5660t_closed : every (GhostNGram.checkLocal c5660M c5660S 1) c5660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5660tl c5660tr (by decide +kernel) c5660tl_closed c5660tr_closed
noncomputable def c5660 : VerifiedNonhalting4 := ⟨c5660M,
  GhostNGram.check_neverHalts c5660M c5660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5660t_closed)⟩
noncomputable def c5661M : Machine 4 := unpackMachine4 21761879497
noncomputable def c5661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xfcbc3f03c403033f0cfd
noncomputable def c5661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5661t⟩
theorem c5661t_closed : every (GhostNGram.checkLocal c5661M c5661S 1) c5661t.values = true := by
  decide +kernel
noncomputable def c5661 : VerifiedNonhalting4 := ⟨c5661M,
  GhostNGram.check_neverHalts c5661M c5661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5661t_closed)⟩
noncomputable def c5662M : Machine 4 := unpackMachine4 21761895497
noncomputable def c5662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f3ff43f233fccfd03c43f10ff00300fc0cfc3ff03fd
noncomputable def c5662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5662t⟩
theorem c5662t_closed : every (GhostNGram.checkLocal c5662M c5662S 1) c5662t.values = true := by
  decide +kernel
noncomputable def c5662 : VerifiedNonhalting4 := ⟨c5662M,
  GhostNGram.check_neverHalts c5662M c5662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5662t_closed)⟩
noncomputable def c5663M : Machine 4 := unpackMachine4 21761903497
noncomputable def c5663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ff43f2f0fc3f133f4ffc00c0cfc03c43fd
noncomputable def c5663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5663t⟩
theorem c5663t_closed : every (GhostNGram.checkLocal c5663M c5663S 1) c5663t.values = true := by
  decide +kernel
noncomputable def c5663 : VerifiedNonhalting4 := ⟨c5663M,
  GhostNGram.check_neverHalts c5663M c5663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5663t_closed)⟩
noncomputable def c5664M : Machine 4 := unpackMachine4 21765111497
noncomputable def c5664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f20f38c3f03c40fd00c00fc33f0cfd
noncomputable def c5664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5664t⟩
theorem c5664t_closed : every (GhostNGram.checkLocal c5664M c5664S 1) c5664t.values = true := by
  decide +kernel
noncomputable def c5664 : VerifiedNonhalting4 := ⟨c5664M,
  GhostNGram.check_neverHalts c5664M c5664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5664t_closed)⟩
noncomputable def c5665M : Machine 4 := unpackMachine4 21768311497
noncomputable def c5665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3f20f380fd00c0cfc03c4cfd
noncomputable def c5665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5665t⟩
theorem c5665t_closed : every (GhostNGram.checkLocal c5665M c5665S 1) c5665t.values = true := by
  decide +kernel
noncomputable def c5665 : VerifiedNonhalting4 := ⟨c5665M,
  GhostNGram.check_neverHalts c5665M c5665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5665t_closed)⟩
noncomputable def c5666M : Machine 4 := unpackMachine4 21771511497
noncomputable def c5666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3bc3f0fc800e03380fd33f4cfc00c0c3003c4032
noncomputable def c5666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5666t⟩
theorem c5666t_closed : every (GhostNGram.checkLocal c5666M c5666S 1) c5666t.values = true := by
  decide +kernel
noncomputable def c5666 : VerifiedNonhalting4 := ⟨c5666M,
  GhostNGram.check_neverHalts c5666M c5666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5666t_closed)⟩
noncomputable def c5667M : Machine 4 := unpackMachine4 21774711497
noncomputable def c5667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffffff03fc3cef0ffcff3ff43f133f4ffc00c0cfc03c43f2
noncomputable def c5667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5667t⟩
theorem c5667t_closed : every (GhostNGram.checkLocal c5667M c5667S 1) c5667t.values = true := by
  decide +kernel
noncomputable def c5667 : VerifiedNonhalting4 := ⟨c5667M,
  GhostNGram.check_neverHalts c5667M c5667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5667t_closed)⟩
noncomputable def c5668M : Machine 4 := unpackMachine4 21781111497
noncomputable def c5668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f0fc83cefcfc0f133f4cfc00c03303ff0ffd
noncomputable def c5668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5668t⟩
theorem c5668t_closed : every (GhostNGram.checkLocal c5668M c5668S 1) c5668t.values = true := by
  decide +kernel
noncomputable def c5668 : VerifiedNonhalting4 := ⟨c5668M,
  GhostNGram.check_neverHalts c5668M c5668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5668t_closed)⟩
noncomputable def c5669M : Machine 4 := unpackMachine4 21787511497
noncomputable def c5669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffd0cc83ce33f4ffc03c4ff000c0cf033f03fd
noncomputable def c5669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5669t⟩
theorem c5669t_closed : every (GhostNGram.checkLocal c5669M c5669S 1) c5669t.values = true := by
  decide +kernel
noncomputable def c5669 : VerifiedNonhalting4 := ⟨c5669M,
  GhostNGram.check_neverHalts c5669M c5669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5669t_closed)⟩
noncomputable def c5670M : Machine 4 := unpackMachine4 21797111497
noncomputable def c5670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc83fe03c403033f0cfd
noncomputable def c5670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5670t⟩
theorem c5670t_closed : every (GhostNGram.checkLocal c5670M c5670S 1) c5670t.values = true := by
  decide +kernel
noncomputable def c5670 : VerifiedNonhalting4 := ⟨c5670M,
  GhostNGram.check_neverHalts c5670M c5670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5670t_closed)⟩
noncomputable def c5671M : Machine 4 := unpackMachine4 21800311497
noncomputable def c5671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc83fe03c403033f0cfd
noncomputable def c5671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5671t⟩
theorem c5671t_closed : every (GhostNGram.checkLocal c5671M c5671S 1) c5671t.values = true := by
  decide +kernel
noncomputable def c5671 : VerifiedNonhalting4 := ⟨c5671M,
  GhostNGram.check_neverHalts c5671M c5671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5671t_closed)⟩
noncomputable def c5672M : Machine 4 := unpackMachine4 21803511497
noncomputable def c5672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3ffbffef3fbc3e33f83fef0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c5672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5672t⟩
theorem c5672t_closed : every (GhostNGram.checkLocal c5672M c5672S 1) c5672t.values = true := by
  decide +kernel
noncomputable def c5672 : VerifiedNonhalting4 := ⟨c5672M,
  GhostNGram.check_neverHalts c5672M c5672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5672t_closed)⟩
noncomputable def c5673M : Machine 4 := unpackMachine4 21806711497
noncomputable def c5673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fc3fef0ffcff3ff4cfd0ff4ffc00c0cfc03c43f2
noncomputable def c5673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5673t⟩
theorem c5673t_closed : every (GhostNGram.checkLocal c5673M c5673S 1) c5673t.values = true := by
  decide +kernel
noncomputable def c5673 : VerifiedNonhalting4 := ⟨c5673M,
  GhostNGram.check_neverHalts c5673M c5673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5673t_closed)⟩
noncomputable def c5674M : Machine 4 := unpackMachine4 21813111497
noncomputable def c5674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3fe3ff43f2f0fc0f10fc4cfc00c03f03ff0cfd
noncomputable def c5674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5674t⟩
theorem c5674t_closed : every (GhostNGram.checkLocal c5674M c5674S 1) c5674t.values = true := by
  decide +kernel
noncomputable def c5674 : VerifiedNonhalting4 := ⟨c5674M,
  GhostNGram.check_neverHalts c5674M c5674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5674t_closed)⟩
noncomputable def c5675M : Machine 4 := unpackMachine4 21816311497
noncomputable def c5675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0fc83fef0fc3f133f4ffc00c0cfc03c4ffd
noncomputable def c5675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5675t⟩
theorem c5675t_closed : every (GhostNGram.checkLocal c5675M c5675S 1) c5675t.values = true := by
  decide +kernel
noncomputable def c5675 : VerifiedNonhalting4 := ⟨c5675M,
  GhostNGram.check_neverHalts c5675M c5675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5675t_closed)⟩
noncomputable def c5676M : Machine 4 := unpackMachine4 21819511497
noncomputable def c5676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3f20ffbc3f03c4cfd00c0cfc3ff0ffd
noncomputable def c5676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5676t⟩
theorem c5676t_closed : every (GhostNGram.checkLocal c5676M c5676S 1) c5676t.values = true := by
  decide +kernel
noncomputable def c5676 : VerifiedNonhalting4 := ⟨c5676M,
  GhostNGram.check_neverHalts c5676M c5676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5676t_closed)⟩
noncomputable def c5677M : Machine 4 := unpackMachine4 21761919497
noncomputable def c5677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffffff0fcbc3ff3fc3f133f4ffc00c0cfc03c4ffd
noncomputable def c5677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5677t⟩
theorem c5677t_closed : every (GhostNGram.checkLocal c5677M c5677S 1) c5677t.values = true := by
  decide +kernel
noncomputable def c5677 : VerifiedNonhalting4 := ⟨c5677M,
  GhostNGram.check_neverHalts c5677M c5677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5677t_closed)⟩
noncomputable def c5678M : Machine 4 := unpackMachine4 23172967497
noncomputable def c5678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0c40f1c3c4cfc00c303cf0f3cfc
noncomputable def c5678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff338c03f00fff20fcb3f23fc8cce
noncomputable def c5678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c5678tl c5678tr
noncomputable def c5678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5678t⟩
theorem c5678tl_closed : every (GhostNGram.checkLocal c5678M c5678S 1) c5678tl.values = true := by
  decide +kernel
theorem c5678tr_closed : every (GhostNGram.checkLocal c5678M c5678S 1) c5678tr.values = true := by
  decide +kernel
theorem c5678t_closed : every (GhostNGram.checkLocal c5678M c5678S 1) c5678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c5678tl c5678tr (by decide +kernel) c5678tl_closed c5678tr_closed
noncomputable def c5678 : VerifiedNonhalting4 := ⟨c5678M,
  GhostNGram.check_neverHalts c5678M c5678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5678t_closed)⟩
noncomputable def c5679M : Machine 4 := unpackMachine4 23812967497
noncomputable def c5679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff338c33ffcb3f23fc8ccec3c7c3103c4cfc00c303cf3f03f2
noncomputable def c5679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5679t⟩
theorem c5679t_closed : every (GhostNGram.checkLocal c5679M c5679S 1) c5679t.values = true := by
  decide +kernel
noncomputable def c5679 : VerifiedNonhalting4 := ⟨c5679M,
  GhostNGram.check_neverHalts c5679M c5679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5679t_closed)⟩
noncomputable def c5680M : Machine 4 := unpackMachine4 23048175497
noncomputable def c5680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccef0ffff2cfc8ff2333b0f1c037cfc00c0cfc03c43f2
noncomputable def c5680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5680t⟩
theorem c5680t_closed : every (GhostNGram.checkLocal c5680M c5680S 1) c5680t.values = true := by
  decide +kernel
noncomputable def c5680 : VerifiedNonhalting4 := ⟨c5680M,
  GhostNGram.check_neverHalts c5680M c5680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5680t_closed)⟩
noncomputable def c5681M : Machine 4 := unpackMachine4 23048215497
noncomputable def c5681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f03343f233380f1c03433000c0c3033f330d
noncomputable def c5681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5681t⟩
theorem c5681t_closed : every (GhostNGram.checkLocal c5681M c5681S 1) c5681t.values = true := by
  decide +kernel
noncomputable def c5681 : VerifiedNonhalting4 := ⟨c5681M,
  GhostNGram.check_neverHalts c5681M c5681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5681t_closed)⟩
noncomputable def c5682M : Machine 4 := unpackMachine4 23048231497
noncomputable def c5682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef0fcc320fc830e03c700d00c3c3033f0ccd
noncomputable def c5682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5682t⟩
theorem c5682t_closed : every (GhostNGram.checkLocal c5682M c5682S 1) c5682t.values = true := by
  decide +kernel
noncomputable def c5682 : VerifiedNonhalting4 := ⟨c5682M,
  GhostNGram.check_neverHalts c5682M c5682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5682t_closed)⟩
noncomputable def c5683M : Machine 4 := unpackMachine4 23048263497
noncomputable def c5683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f70f100f4c3100c0cfcf3f00f1
noncomputable def c5683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef3380cecfc8ff2ffcb0ce
noncomputable def c5683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5683tl c5683tr
noncomputable def c5683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5683t⟩
theorem c5683tl_closed : every (GhostNGram.checkLocal c5683M c5683S 1) c5683tl.values = true := by
  decide +kernel
theorem c5683tr_closed : every (GhostNGram.checkLocal c5683M c5683S 1) c5683tr.values = true := by
  decide +kernel
theorem c5683t_closed : every (GhostNGram.checkLocal c5683M c5683S 1) c5683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5683tl c5683tr (by decide +kernel) c5683tl_closed c5683tr_closed
noncomputable def c5683 : VerifiedNonhalting4 := ⟨c5683M,
  GhostNGram.check_neverHalts c5683M c5683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5683t_closed)⟩
noncomputable def c5684M : Machine 4 := unpackMachine4 23048295497
noncomputable def c5684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3ff00f10fc4ff000c0cf00fc0cfc
noncomputable def c5684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccce0ff73fd0fc8fce
noncomputable def c5684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c5684tl c5684tr
noncomputable def c5684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5684t⟩
theorem c5684tl_closed : every (GhostNGram.checkLocal c5684M c5684S 1) c5684tl.values = true := by
  decide +kernel
theorem c5684tr_closed : every (GhostNGram.checkLocal c5684M c5684S 1) c5684tr.values = true := by
  decide +kernel
theorem c5684t_closed : every (GhostNGram.checkLocal c5684M c5684S 1) c5684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c5684tl c5684tr (by decide +kernel) c5684tl_closed c5684tr_closed
noncomputable def c5684 : VerifiedNonhalting4 := ⟨c5684M,
  GhostNGram.check_neverHalts c5684M c5684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5684t_closed)⟩
noncomputable def c5685M : Machine 4 := unpackMachine4 23048303497
noncomputable def c5685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0fc4ff1c0f40f100c0cfc3ff0cf1
noncomputable def c5685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3f3bc3ff3fccce0ff73fd0fc83ce
noncomputable def c5685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c5685tl c5685tr
noncomputable def c5685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5685t⟩
theorem c5685tl_closed : every (GhostNGram.checkLocal c5685M c5685S 1) c5685tl.values = true := by
  decide +kernel
theorem c5685tr_closed : every (GhostNGram.checkLocal c5685M c5685S 1) c5685tr.values = true := by
  decide +kernel
theorem c5685t_closed : every (GhostNGram.checkLocal c5685M c5685S 1) c5685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c5685tl c5685tr (by decide +kernel) c5685tl_closed c5685tr_closed
noncomputable def c5685 : VerifiedNonhalting4 := ⟨c5685M,
  GhostNGram.check_neverHalts c5685M c5685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5685t_closed)⟩
noncomputable def c5686M : Machine 4 := unpackMachine4 23051391497
noncomputable def c5686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40cdc337cfc00c0c3033f00f1
noncomputable def c5686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef33800ecfc8ff2ffcb00e
noncomputable def c5686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5686tl c5686tr
noncomputable def c5686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5686t⟩
theorem c5686tl_closed : every (GhostNGram.checkLocal c5686M c5686S 1) c5686tl.values = true := by
  decide +kernel
theorem c5686tr_closed : every (GhostNGram.checkLocal c5686M c5686S 1) c5686tr.values = true := by
  decide +kernel
theorem c5686t_closed : every (GhostNGram.checkLocal c5686M c5686S 1) c5686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5686tl c5686tr (by decide +kernel) c5686tl_closed c5686tr_closed
noncomputable def c5686 : VerifiedNonhalting4 := ⟨c5686M,
  GhostNGram.check_neverHalts c5686M c5686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5686t_closed)⟩
noncomputable def c5687M : Machine 4 := unpackMachine4 23051431497
noncomputable def c5687tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c43ffc003c730fc3ffc030fc0cff03ff0ccfc0f3f0cc3c000300c0c030f00cfc33ff0
noncomputable def c5687tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cc8c33203cc80332000cb0032c0cc83fcdc3f34cfcd30f3700cd00f3703cd03f373fcd
noncomputable def c5687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c5687tll c5687tlr
noncomputable def c5687trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033800cec033b0f0e300380f0e33c38000e03fcb0ff2c0fc83f32cfcc803f230fcb000e
noncomputable def c5687trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3c3fcf3ffcff38cfce0ff38f03f03f3833ceccf3b03cecc33803ce30f3b0fce
noncomputable def c5687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c5687trl c5687trr
noncomputable def c5687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c5687tl c5687tr
noncomputable def c5687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c5687t⟩
theorem c5687tll_closed : every (GhostNGram.checkLocal c5687M c5687S 2) c5687tll.values = true := by
  decide +kernel
theorem c5687tlr_closed : every (GhostNGram.checkLocal c5687M c5687S 2) c5687tlr.values = true := by
  decide +kernel
theorem c5687tl_closed : every (GhostNGram.checkLocal c5687M c5687S 2) c5687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c5687tll c5687tlr (by decide +kernel) c5687tll_closed c5687tlr_closed
theorem c5687trl_closed : every (GhostNGram.checkLocal c5687M c5687S 2) c5687trl.values = true := by
  decide +kernel
theorem c5687trr_closed : every (GhostNGram.checkLocal c5687M c5687S 2) c5687trr.values = true := by
  decide +kernel
theorem c5687tr_closed : every (GhostNGram.checkLocal c5687M c5687S 2) c5687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c5687trl c5687trr (by decide +kernel) c5687trl_closed c5687trr_closed
theorem c5687t_closed : every (GhostNGram.checkLocal c5687M c5687S 2) c5687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c5687tl c5687tr (by decide +kernel) c5687tl_closed c5687tr_closed
noncomputable def c5687 : VerifiedNonhalting4 := ⟨c5687M,
  GhostNGram.check_neverHalts c5687M c5687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5687t_closed)⟩
noncomputable def c5688M : Machine 4 := unpackMachine4 23051463497
noncomputable def c5688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f130f7cfc00c0c3033f3c31
noncomputable def c5688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc038ccef338ff200c83f2cfcbff2
noncomputable def c5688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c5688tl c5688tr
noncomputable def c5688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5688t⟩
theorem c5688tl_closed : every (GhostNGram.checkLocal c5688M c5688S 1) c5688tl.values = true := by
  decide +kernel
theorem c5688tr_closed : every (GhostNGram.checkLocal c5688M c5688S 1) c5688tr.values = true := by
  decide +kernel
theorem c5688t_closed : every (GhostNGram.checkLocal c5688M c5688S 1) c5688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c5688tl c5688tr (by decide +kernel) c5688tl_closed c5688tr_closed
noncomputable def c5688 : VerifiedNonhalting4 := ⟨c5688M,
  GhostNGram.check_neverHalts c5688M c5688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5688t_closed)⟩
noncomputable def c5689M : Machine 4 := unpackMachine4 23051471497
noncomputable def c5689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c5689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3038ccef33bff20fcb3f23fcb00e
noncomputable def c5689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5689tl c5689tr
noncomputable def c5689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5689t⟩
theorem c5689tl_closed : every (GhostNGram.checkLocal c5689M c5689S 1) c5689tl.values = true := by
  decide +kernel
theorem c5689tr_closed : every (GhostNGram.checkLocal c5689M c5689S 1) c5689tr.values = true := by
  decide +kernel
theorem c5689t_closed : every (GhostNGram.checkLocal c5689M c5689S 1) c5689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5689tl c5689tr (by decide +kernel) c5689tl_closed c5689tr_closed
noncomputable def c5689 : VerifiedNonhalting4 := ⟨c5689M,
  GhostNGram.check_neverHalts c5689M c5689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5689t_closed)⟩
noncomputable def c5690M : Machine 4 := unpackMachine4 23051479497
noncomputable def c5690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80fdc3f4032f3f00f100c0c3033f30f1
noncomputable def c5690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcccef338c3fc0380ce3fcbff2003b0ce
noncomputable def c5690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5690tl c5690tr
noncomputable def c5690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5690t⟩
theorem c5690tl_closed : every (GhostNGram.checkLocal c5690M c5690S 1) c5690tl.values = true := by
  decide +kernel
theorem c5690tr_closed : every (GhostNGram.checkLocal c5690M c5690S 1) c5690tr.values = true := by
  decide +kernel
theorem c5690t_closed : every (GhostNGram.checkLocal c5690M c5690S 1) c5690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5690tl c5690tr (by decide +kernel) c5690tl_closed c5690tr_closed
noncomputable def c5690 : VerifiedNonhalting4 := ⟨c5690M,
  GhostNGram.check_neverHalts c5690M c5690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5690t_closed)⟩
noncomputable def c5691M : Machine 4 := unpackMachine4 23051495497
noncomputable def c5691tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0cfcf3f03fccfc0ff000c0c300fc3ff0
noncomputable def c5691tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdcfc4ff103c70f10fc7ff1
noncomputable def c5691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c5691tll c5691tlr
noncomputable def c5691trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33800ec0380cecfc8ff2fff40320fcbff2
noncomputable def c5691trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3f3bfcef3383cecf3bc3f
noncomputable def c5691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c5691trl c5691trr
noncomputable def c5691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5691tl c5691tr
noncomputable def c5691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5691t⟩
theorem c5691tll_closed : every (GhostNGram.checkLocal c5691M c5691S 1) c5691tll.values = true := by
  decide +kernel
theorem c5691tlr_closed : every (GhostNGram.checkLocal c5691M c5691S 1) c5691tlr.values = true := by
  decide +kernel
theorem c5691tl_closed : every (GhostNGram.checkLocal c5691M c5691S 1) c5691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c5691tll c5691tlr (by decide +kernel) c5691tll_closed c5691tlr_closed
theorem c5691trl_closed : every (GhostNGram.checkLocal c5691M c5691S 1) c5691trl.values = true := by
  decide +kernel
theorem c5691trr_closed : every (GhostNGram.checkLocal c5691M c5691S 1) c5691trr.values = true := by
  decide +kernel
theorem c5691tr_closed : every (GhostNGram.checkLocal c5691M c5691S 1) c5691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c5691trl c5691trr (by decide +kernel) c5691trl_closed c5691trr_closed
theorem c5691t_closed : every (GhostNGram.checkLocal c5691M c5691S 1) c5691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5691tl c5691tr (by decide +kernel) c5691tl_closed c5691tr_closed
noncomputable def c5691 : VerifiedNonhalting4 := ⟨c5691M,
  GhostNGram.check_neverHalts c5691M c5691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5691t_closed)⟩
noncomputable def c5692M : Machine 4 := unpackMachine4 23051503497
noncomputable def c5692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcb0fd00cbff1cfc4ff103f70f1fff00f1f3f003030c0cfc3ff03f1
noncomputable def c5692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3f383cecf3bfce33380cec33800e3fcbff2c03bcce
noncomputable def c5692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5692tl c5692tr
noncomputable def c5692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5692t⟩
theorem c5692tl_closed : every (GhostNGram.checkLocal c5692M c5692S 1) c5692tl.values = true := by
  decide +kernel
theorem c5692tr_closed : every (GhostNGram.checkLocal c5692M c5692S 1) c5692tr.values = true := by
  decide +kernel
theorem c5692t_closed : every (GhostNGram.checkLocal c5692M c5692S 1) c5692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5692tl c5692tr (by decide +kernel) c5692tl_closed c5692tr_closed
noncomputable def c5692 : VerifiedNonhalting4 := ⟨c5692M,
  GhostNGram.check_neverHalts c5692M c5692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5692t_closed)⟩
noncomputable def c5693M : Machine 4 := unpackMachine4 23051511497
noncomputable def c5693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7cfc00c0c3033f00f1
noncomputable def c5693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef33bff20fcb3f23fcb00e
noncomputable def c5693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5693tl c5693tr
noncomputable def c5693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5693t⟩
theorem c5693tl_closed : every (GhostNGram.checkLocal c5693M c5693S 1) c5693tl.values = true := by
  decide +kernel
theorem c5693tr_closed : every (GhostNGram.checkLocal c5693M c5693S 1) c5693tr.values = true := by
  decide +kernel
theorem c5693t_closed : every (GhostNGram.checkLocal c5693M c5693S 1) c5693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5693tl c5693tr (by decide +kernel) c5693tl_closed c5693tr_closed
noncomputable def c5693 : VerifiedNonhalting4 := ⟨c5693M,
  GhostNGram.check_neverHalts c5693M c5693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5693t_closed)⟩
noncomputable def c5694M : Machine 4 := unpackMachine4 23182567497
noncomputable def c5694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303ff0ffcce0fc8ccef00c0f133c8cfc00c3c3cc0c7cf2
noncomputable def c5694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5694t⟩
theorem c5694t_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694t.values = true := by
  decide +kernel
noncomputable def c5694 : VerifiedNonhalting4 := ⟨c5694M,
  GhostNGram.check_neverHalts c5694M c5694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5694t_closed)⟩
noncomputable def c5695M : Machine 4 := unpackMachine4 23822567497
noncomputable def c5695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303ff0ffcce0fc8ccef0cc0f133c8cfc00c3c3cf0c7cf2
noncomputable def c5695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5695t⟩
theorem c5695t_closed : every (GhostNGram.checkLocal c5695M c5695S 1) c5695t.values = true := by
  decide +kernel
noncomputable def c5695 : VerifiedNonhalting4 := ⟨c5695M,
  GhostNGram.check_neverHalts c5695M c5695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5695t_closed)⟩
noncomputable def c5696M : Machine 4 := unpackMachine4 23316967497
noncomputable def c5696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f3f00f1c3c4f3cfcf033c00c3c3cccf0cfc
noncomputable def c5696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ffc3ff00ccc3f30fcce000fff2cfc8ff2333b003
noncomputable def c5696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5696tl c5696tr
noncomputable def c5696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5696t⟩
theorem c5696tl_closed : every (GhostNGram.checkLocal c5696M c5696S 1) c5696tl.values = true := by
  decide +kernel
theorem c5696tr_closed : every (GhostNGram.checkLocal c5696M c5696S 1) c5696tr.values = true := by
  decide +kernel
theorem c5696t_closed : every (GhostNGram.checkLocal c5696M c5696S 1) c5696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5696tl c5696tr (by decide +kernel) c5696tl_closed c5696tr_closed
noncomputable def c5696 : VerifiedNonhalting4 := ⟨c5696M,
  GhostNGram.check_neverHalts c5696M c5696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5696t_closed)⟩
noncomputable def c5697M : Machine 4 := unpackMachine4 23444967497
noncomputable def c5697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccce330c0f100c033c33f03f2
noncomputable def c5697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5697t⟩
theorem c5697t_closed : every (GhostNGram.checkLocal c5697M c5697S 1) c5697t.values = true := by
  decide +kernel
noncomputable def c5697 : VerifiedNonhalting4 := ⟨c5697M,
  GhostNGram.check_neverHalts c5697M c5697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5697t_closed)⟩
noncomputable def c5698M : Machine 4 := unpackMachine4 23572967497
noncomputable def c5698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfccce330fc3f03c43f200c033c33f030e
noncomputable def c5698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5698t⟩
theorem c5698t_closed : every (GhostNGram.checkLocal c5698M c5698S 1) c5698t.values = true := by
  decide +kernel
noncomputable def c5698 : VerifiedNonhalting4 := ⟨c5698M,
  GhostNGram.check_neverHalts c5698M c5698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5698t_closed)⟩
noncomputable def c5699M : Machine 4 := unpackMachine4 23636967497
noncomputable def c5699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3380f103c83f20cf0f3c00c033030f0cfc
noncomputable def c5699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcc3f00ff03330cc3f
noncomputable def c5699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c5699tl c5699tr
noncomputable def c5699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5699t⟩
theorem c5699tl_closed : every (GhostNGram.checkLocal c5699M c5699S 1) c5699tl.values = true := by
  decide +kernel
theorem c5699tr_closed : every (GhostNGram.checkLocal c5699M c5699S 1) c5699tr.values = true := by
  decide +kernel
theorem c5699t_closed : every (GhostNGram.checkLocal c5699M c5699S 1) c5699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c5699tl c5699tr (by decide +kernel) c5699tl_closed c5699tr_closed
noncomputable def c5699 : VerifiedNonhalting4 := ⟨c5699M,
  GhostNGram.check_neverHalts c5699M c5699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5699t_closed)⟩
noncomputable def c5700M : Machine 4 := unpackMachine4 23956967497
noncomputable def c5700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccce33cc0f100c033c33f03f2
noncomputable def c5700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5700t⟩
theorem c5700t_closed : every (GhostNGram.checkLocal c5700M c5700S 1) c5700t.values = true := by
  decide +kernel
noncomputable def c5700 : VerifiedNonhalting4 := ⟨c5700M,
  GhostNGram.check_neverHalts c5700M c5700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5700t_closed)⟩
noncomputable def c5701M : Machine 4 := unpackMachine4 24084967497
noncomputable def c5701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce3ff00f10fc8cfc00c03300cf03fc
noncomputable def c5701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc3f3f38cf33fcff3f
noncomputable def c5701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c5701tl c5701tr
noncomputable def c5701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5701t⟩
theorem c5701tl_closed : every (GhostNGram.checkLocal c5701M c5701S 1) c5701tl.values = true := by
  decide +kernel
theorem c5701tr_closed : every (GhostNGram.checkLocal c5701M c5701S 1) c5701tr.values = true := by
  decide +kernel
theorem c5701t_closed : every (GhostNGram.checkLocal c5701M c5701S 1) c5701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c5701tl c5701tr (by decide +kernel) c5701tl_closed c5701tr_closed
noncomputable def c5701 : VerifiedNonhalting4 := ⟨c5701M,
  GhostNGram.check_neverHalts c5701M c5701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5701t_closed)⟩
noncomputable def c5702M : Machine 4 := unpackMachine4 24212967497
noncomputable def c5702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcff33f38cf3f0fccce03c43f233f00300cc033c3ff03ce
noncomputable def c5702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5702t⟩
theorem c5702t_closed : every (GhostNGram.checkLocal c5702M c5702S 1) c5702t.values = true := by
  decide +kernel
noncomputable def c5702 : VerifiedNonhalting4 := ⟨c5702M,
  GhostNGram.check_neverHalts c5702M c5702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5702t_closed)⟩
noncomputable def c5703M : Machine 4 := unpackMachine4 24276967497
noncomputable def c5703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fccf33fcfcff33380f10fc8cfc00c033c3ff0fce
noncomputable def c5703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5703t⟩
theorem c5703t_closed : every (GhostNGram.checkLocal c5703M c5703S 1) c5703t.values = true := by
  decide +kernel
noncomputable def c5703 : VerifiedNonhalting4 := ⟨c5703M,
  GhostNGram.check_neverHalts c5703M c5703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5703t_closed)⟩
noncomputable def c5704M : Machine 4 := unpackMachine4 23064175497
noncomputable def c5704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3f383f2333bc3f0fc4ffc03c43f000c00f033f030d
noncomputable def c5704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5704t⟩
theorem c5704t_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704t.values = true := by
  decide +kernel
noncomputable def c5704 : VerifiedNonhalting4 := ⟨c5704M,
  GhostNGram.check_neverHalts c5704M c5704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5704t_closed)⟩
noncomputable def c5705M : Machine 4 := unpackMachine4 23064183497
noncomputable def c5705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8cce03c403033f030d
noncomputable def c5705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5705t⟩
theorem c5705t_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705t.values = true := by
  decide +kernel
noncomputable def c5705 : VerifiedNonhalting4 := ⟨c5705M,
  GhostNGram.check_neverHalts c5705M c5705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5705t_closed)⟩
noncomputable def c5706M : Machine 4 := unpackMachine4 23064215497
noncomputable def c5706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcccef0fc30d00c0cfc03c43f2
noncomputable def c5706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5706t⟩
theorem c5706t_closed : every (GhostNGram.checkLocal c5706M c5706S 1) c5706t.values = true := by
  decide +kernel
noncomputable def c5706 : VerifiedNonhalting4 := ⟨c5706M,
  GhostNGram.check_neverHalts c5706M c5706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5706t_closed)⟩
noncomputable def c5707M : Machine 4 := unpackMachine4 23064231497
noncomputable def c5707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334ffc03c430d33c0ff000c0c303cc0cfc
noncomputable def c5707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fccce00c83320fc8fce
noncomputable def c5707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5707tl c5707tr
noncomputable def c5707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5707t⟩
theorem c5707tl_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707tl.values = true := by
  decide +kernel
theorem c5707tr_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707tr.values = true := by
  decide +kernel
theorem c5707t_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5707tl c5707tr (by decide +kernel) c5707tl_closed c5707tr_closed
noncomputable def c5707 : VerifiedNonhalting4 := ⟨c5707M,
  GhostNGram.check_neverHalts c5707M c5707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5707t_closed)⟩
noncomputable def c5708M : Machine 4 := unpackMachine4 23064255497
noncomputable def c5708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ff43f233380f100c0cf033f033d
noncomputable def c5708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5708t⟩
theorem c5708t_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708t.values = true := by
  decide +kernel
noncomputable def c5708 : VerifiedNonhalting4 := ⟨c5708M,
  GhostNGram.check_neverHalts c5708M c5708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5708t_closed)⟩
noncomputable def c5709M : Machine 4 := unpackMachine4 23064295497
noncomputable def c5709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccce3f3bf3f0cf40f10fc4cfc00c00f03ff03f2
noncomputable def c5709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5709t⟩
theorem c5709t_closed : every (GhostNGram.checkLocal c5709M c5709S 1) c5709t.values = true := by
  decide +kernel
noncomputable def c5709 : VerifiedNonhalting4 := ⟨c5709M,
  GhostNGram.check_neverHalts c5709M c5709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5709t_closed)⟩
noncomputable def c5710M : Machine 4 := unpackMachine4 23064303497
noncomputable def c5710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcccef0fc33d00c0cfc03c43f2
noncomputable def c5710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5710t⟩
theorem c5710t_closed : every (GhostNGram.checkLocal c5710M c5710S 1) c5710t.values = true := by
  decide +kernel
noncomputable def c5710 : VerifiedNonhalting4 := ⟨c5710M,
  GhostNGram.check_neverHalts c5710M c5710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5710t_closed)⟩
noncomputable def c5711M : Machine 4 := unpackMachine4 23067383497
noncomputable def c5711t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce3c0fc0c3200fc8030e003c4030d000c033300c3f00ccd
noncomputable def c5711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c5711t⟩
theorem c5711t_closed : every (GhostNGram.checkLocal c5711M c5711S 2) c5711t.values = true := by
  decide +kernel
noncomputable def c5711 : VerifiedNonhalting4 := ⟨c5711M,
  GhostNGram.check_neverHalts c5711M c5711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5711t_closed)⟩
noncomputable def c5712M : Machine 4 := unpackMachine4 23067391497
noncomputable def c5712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfc30e0fc800e33380f10334f3000c0c3033f0032
noncomputable def c5712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5712t⟩
theorem c5712t_closed : every (GhostNGram.checkLocal c5712M c5712S 1) c5712t.values = true := by
  decide +kernel
noncomputable def c5712 : VerifiedNonhalting4 := ⟨c5712M,
  GhostNGram.check_neverHalts c5712M c5712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5712t_closed)⟩
noncomputable def c5713M : Machine 4 := unpackMachine4 23067415497
noncomputable def c5713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfc30e00c83f23338cfc03c433000c0c303cc00cd
noncomputable def c5713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5713t⟩
theorem c5713t_closed : every (GhostNGram.checkLocal c5713M c5713S 1) c5713t.values = true := by
  decide +kernel
noncomputable def c5713 : VerifiedNonhalting4 := ⟨c5713M,
  GhostNGram.check_neverHalts c5713M c5713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5713t_closed)⟩
noncomputable def c5714M : Machine 4 := unpackMachine4 23067431497
noncomputable def c5714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34ffc03c40cd33c0ff000c0c303cc0cfc
noncomputable def c5714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fccce0cc83f20c38fce
noncomputable def c5714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5714tl c5714tr
noncomputable def c5714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5714t⟩
theorem c5714tl_closed : every (GhostNGram.checkLocal c5714M c5714S 1) c5714tl.values = true := by
  decide +kernel
theorem c5714tr_closed : every (GhostNGram.checkLocal c5714M c5714S 1) c5714tr.values = true := by
  decide +kernel
theorem c5714t_closed : every (GhostNGram.checkLocal c5714M c5714S 1) c5714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5714tl c5714tr (by decide +kernel) c5714tl_closed c5714tr_closed
noncomputable def c5714 : VerifiedNonhalting4 := ⟨c5714M,
  GhostNGram.check_neverHalts c5714M c5714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5714t_closed)⟩
noncomputable def c5715M : Machine 4 := unpackMachine4 23067463497
noncomputable def c5715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f7f3103c7cf133f0ffc00c0c303cc3c31
noncomputable def c5715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff0c38cce03f40320fc8fce
noncomputable def c5715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c5715tl c5715tr
noncomputable def c5715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5715t⟩
theorem c5715tl_closed : every (GhostNGram.checkLocal c5715M c5715S 1) c5715tl.values = true := by
  decide +kernel
theorem c5715tr_closed : every (GhostNGram.checkLocal c5715M c5715S 1) c5715tr.values = true := by
  decide +kernel
theorem c5715t_closed : every (GhostNGram.checkLocal c5715M c5715S 1) c5715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c5715tl c5715tr (by decide +kernel) c5715tl_closed c5715tr_closed
noncomputable def c5715 : VerifiedNonhalting4 := ⟨c5715M,
  GhostNGram.check_neverHalts c5715M c5715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5715t_closed)⟩
noncomputable def c5716M : Machine 4 := unpackMachine4 23067471497
noncomputable def c5716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f333bc3f0c3800e3038f0e00c80f103f4f3000c0c3033f03f2
noncomputable def c5716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5716t⟩
theorem c5716t_closed : every (GhostNGram.checkLocal c5716M c5716S 1) c5716t.values = true := by
  decide +kernel
noncomputable def c5716 : VerifiedNonhalting4 := ⟨c5716M,
  GhostNGram.check_neverHalts c5716M c5716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5716t_closed)⟩
noncomputable def c5717M : Machine 4 := unpackMachine4 23067479497
noncomputable def c5717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3320fc83fd03c40fd00c8ff033f0f3000c0c3033c0ffc
noncomputable def c5717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcc3ff0fc3ce0338cce3f38f3f
noncomputable def c5717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c5717tl c5717tr
noncomputable def c5717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5717t⟩
theorem c5717tl_closed : every (GhostNGram.checkLocal c5717M c5717S 1) c5717tl.values = true := by
  decide +kernel
theorem c5717tr_closed : every (GhostNGram.checkLocal c5717M c5717S 1) c5717tr.values = true := by
  decide +kernel
theorem c5717t_closed : every (GhostNGram.checkLocal c5717M c5717S 1) c5717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c5717tl c5717tr (by decide +kernel) c5717tl_closed c5717tr_closed
noncomputable def c5717 : VerifiedNonhalting4 := ⟨c5717M,
  GhostNGram.check_neverHalts c5717M c5717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5717t_closed)⟩
noncomputable def c5718M : Machine 4 := unpackMachine4 23067495497
noncomputable def c5718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3ff00f10fc43f000c0c303cc0cfc
noncomputable def c5718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcfce0fc830e333bc3f
noncomputable def c5718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5718tl c5718tr
noncomputable def c5718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5718t⟩
theorem c5718tl_closed : every (GhostNGram.checkLocal c5718M c5718S 1) c5718tl.values = true := by
  decide +kernel
theorem c5718tr_closed : every (GhostNGram.checkLocal c5718M c5718S 1) c5718tr.values = true := by
  decide +kernel
theorem c5718t_closed : every (GhostNGram.checkLocal c5718M c5718S 1) c5718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5718tl c5718tr (by decide +kernel) c5718tl_closed c5718tr_closed
noncomputable def c5718 : VerifiedNonhalting4 := ⟨c5718M,
  GhostNGram.check_neverHalts c5718M c5718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5718t_closed)⟩
noncomputable def c5719M : Machine 4 := unpackMachine4 23067503497
noncomputable def c5719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f10fc4cfc00c0c303cc0ffc
noncomputable def c5719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcfce0fc830e333bc3f
noncomputable def c5719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5719tl c5719tr
noncomputable def c5719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5719t⟩
theorem c5719tl_closed : every (GhostNGram.checkLocal c5719M c5719S 1) c5719tl.values = true := by
  decide +kernel
theorem c5719tr_closed : every (GhostNGram.checkLocal c5719M c5719S 1) c5719tr.values = true := by
  decide +kernel
theorem c5719t_closed : every (GhostNGram.checkLocal c5719M c5719S 1) c5719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5719tl c5719tr (by decide +kernel) c5719tl_closed c5719tr_closed
noncomputable def c5719 : VerifiedNonhalting4 := ⟨c5719M,
  GhostNGram.check_neverHalts c5719M c5719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5719t_closed)⟩
noncomputable def c5720M : Machine 4 := unpackMachine4 23067511497
noncomputable def c5720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f0fc830e33380f103f4f3000c0c3033f0032
noncomputable def c5720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5720t⟩
theorem c5720t_closed : every (GhostNGram.checkLocal c5720M c5720S 1) c5720t.values = true := by
  decide +kernel
noncomputable def c5720 : VerifiedNonhalting4 := ⟨c5720M,
  GhostNGram.check_neverHalts c5720M c5720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5720t_closed)⟩
noncomputable def c5721M : Machine 4 := unpackMachine4 23454567497
noncomputable def c5721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfff3ff30fc03fc0fc3f0fc80f103c8f3c00c0c3c33f0cce
noncomputable def c5721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5721t⟩
theorem c5721t_closed : every (GhostNGram.checkLocal c5721M c5721S 1) c5721t.values = true := by
  decide +kernel
noncomputable def c5721 : VerifiedNonhalting4 := ⟨c5721M,
  GhostNGram.check_neverHalts c5721M c5721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5721t_closed)⟩
noncomputable def c5722M : Machine 4 := unpackMachine4 23582567497
noncomputable def c5722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30380f20fc8cfc00c0c3c3cf00f1
noncomputable def c5722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f0cffcc3333bc03fc0c03f
noncomputable def c5722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c5722tl c5722tr
noncomputable def c5722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5722t⟩
theorem c5722tl_closed : every (GhostNGram.checkLocal c5722M c5722S 1) c5722tl.values = true := by
  decide +kernel
theorem c5722tr_closed : every (GhostNGram.checkLocal c5722M c5722S 1) c5722tr.values = true := by
  decide +kernel
theorem c5722t_closed : every (GhostNGram.checkLocal c5722M c5722S 1) c5722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c5722tl c5722tr (by decide +kernel) c5722tl_closed c5722tr_closed
noncomputable def c5722 : VerifiedNonhalting4 := ⟨c5722M,
  GhostNGram.check_neverHalts c5722M c5722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5722t_closed)⟩
noncomputable def c5723M : Machine 4 := unpackMachine4 23902567497
noncomputable def c5723t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03f00cfff00e0c338f0f3003c40cf2000c0333c0c3f003f2
noncomputable def c5723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c5723t⟩
theorem c5723t_closed : every (GhostNGram.checkLocal c5723M c5723S 2) c5723t.values = true := by
  decide +kernel
noncomputable def c5723 : VerifiedNonhalting4 := ⟨c5723M,
  GhostNGram.check_neverHalts c5723M c5723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5723t_closed)⟩
noncomputable def c5724M : Machine 4 := unpackMachine4 24094567497
noncomputable def c5724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce03c40f20fc8cfc00c0c3c3cf0ffc
noncomputable def c5724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c5724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c5724tl c5724tr
noncomputable def c5724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5724t⟩
theorem c5724tl_closed : every (GhostNGram.checkLocal c5724M c5724S 1) c5724tl.values = true := by
  decide +kernel
theorem c5724tr_closed : every (GhostNGram.checkLocal c5724M c5724S 1) c5724tr.values = true := by
  decide +kernel
theorem c5724t_closed : every (GhostNGram.checkLocal c5724M c5724S 1) c5724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c5724tl c5724tr (by decide +kernel) c5724tl_closed c5724tr_closed
noncomputable def c5724 : VerifiedNonhalting4 := ⟨c5724M,
  GhostNGram.check_neverHalts c5724M c5724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5724t_closed)⟩
noncomputable def c5725M : Machine 4 := unpackMachine4 23204967497
noncomputable def c5725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc3f0fc8cfef3f80f133c8cfc00c3c3cc0c7cf2
noncomputable def c5725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5725t⟩
theorem c5725t_closed : every (GhostNGram.checkLocal c5725M c5725S 1) c5725t.values = true := by
  decide +kernel
noncomputable def c5725 : VerifiedNonhalting4 := ⟨c5725M,
  GhostNGram.check_neverHalts c5725M c5725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5725t_closed)⟩
noncomputable def c5726M : Machine 4 := unpackMachine4 23844967497
noncomputable def c5726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc33f0c40f100c3c3c33f03f2
noncomputable def c5726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5726t⟩
theorem c5726t_closed : every (GhostNGram.checkLocal c5726M c5726S 1) c5726t.values = true := by
  decide +kernel
noncomputable def c5726 : VerifiedNonhalting4 := ⟨c5726M,
  GhostNGram.check_neverHalts c5726M c5726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5726t_closed)⟩
noncomputable def c5727M : Machine 4 := unpackMachine4 23080191497
noncomputable def c5727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f13037c0df3f0c3100c0c3033f00f1
noncomputable def c5727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff0fe33fbcfeffc803e0fcb3f23fc80fe
noncomputable def c5727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5727tl c5727tr
noncomputable def c5727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5727t⟩
theorem c5727tl_closed : every (GhostNGram.checkLocal c5727M c5727S 1) c5727tl.values = true := by
  decide +kernel
theorem c5727tr_closed : every (GhostNGram.checkLocal c5727M c5727S 1) c5727tr.values = true := by
  decide +kernel
theorem c5727t_closed : every (GhostNGram.checkLocal c5727M c5727S 1) c5727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5727tl c5727tr (by decide +kernel) c5727tl_closed c5727tr_closed
noncomputable def c5727 : VerifiedNonhalting4 := ⟨c5727M,
  GhostNGram.check_neverHalts c5727M c5727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5727t_closed)⟩
noncomputable def c5728M : Machine 4 := unpackMachine4 23080231497
noncomputable def c5728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc8c3e33f80f100c0cfcf0c7c0d
noncomputable def c5728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5728t⟩
theorem c5728t_closed : every (GhostNGram.checkLocal c5728M c5728S 1) c5728t.values = true := by
  decide +kernel
noncomputable def c5728 : VerifiedNonhalting4 := ⟨c5728M,
  GhostNGram.check_neverHalts c5728M c5728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5728t_closed)⟩
noncomputable def c5729M : Machine 4 := unpackMachine4 23080263497
noncomputable def c5729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc8cfef3f80f100c0cfcf0c7c3d
noncomputable def c5729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5729t⟩
theorem c5729t_closed : every (GhostNGram.checkLocal c5729M c5729S 1) c5729t.values = true := by
  decide +kernel
noncomputable def c5729 : VerifiedNonhalting4 := ⟨c5729M,
  GhostNGram.check_neverHalts c5729M c5729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5729t_closed)⟩
noncomputable def c5730M : Machine 4 := unpackMachine4 23080271497
noncomputable def c5730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0fbc320fc8cfe33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c5730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5730t⟩
theorem c5730t_closed : every (GhostNGram.checkLocal c5730M c5730S 1) c5730t.values = true := by
  decide +kernel
noncomputable def c5730 : VerifiedNonhalting4 := ⟨c5730M,
  GhostNGram.check_neverHalts c5730M c5730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5730t_closed)⟩
noncomputable def c5731M : Machine 4 := unpackMachine4 23080295497
noncomputable def c5731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8cfe03c403033f3c3d
noncomputable def c5731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5731t⟩
theorem c5731t_closed : every (GhostNGram.checkLocal c5731M c5731S 1) c5731t.values = true := by
  decide +kernel
noncomputable def c5731 : VerifiedNonhalting4 := ⟨c5731M,
  GhostNGram.check_neverHalts c5731M c5731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5731t_closed)⟩
noncomputable def c5732M : Machine 4 := unpackMachine4 23080303497
noncomputable def c5732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c0cfc3ff03f1
noncomputable def c5732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccfe3ff7ffd0fc8ffe
noncomputable def c5732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5732tl c5732tr
noncomputable def c5732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5732t⟩
theorem c5732tl_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732tl.values = true := by
  decide +kernel
theorem c5732tr_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732tr.values = true := by
  decide +kernel
theorem c5732t_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5732tl c5732tr (by decide +kernel) c5732tl_closed c5732tr_closed
noncomputable def c5732 : VerifiedNonhalting4 := ⟨c5732M,
  GhostNGram.check_neverHalts c5732M c5732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5732t_closed)⟩
noncomputable def c5733M : Machine 4 := unpackMachine4 23080311497
noncomputable def c5733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8cfe03c403033f3c3d
noncomputable def c5733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5733t⟩
theorem c5733t_closed : every (GhostNGram.checkLocal c5733M c5733S 1) c5733t.values = true := by
  decide +kernel
noncomputable def c5733 : VerifiedNonhalting4 := ⟨c5733M,
  GhostNGram.check_neverHalts c5733M c5733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5733t_closed)⟩
noncomputable def c5734M : Machine 4 := unpackMachine4 23080319497
noncomputable def c5734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff40f100c0cfc3ff3c3d
noncomputable def c5734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33f83fe3ff8cff
noncomputable def c5734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5734tl c5734tr
noncomputable def c5734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5734t⟩
theorem c5734tl_closed : every (GhostNGram.checkLocal c5734M c5734S 1) c5734tl.values = true := by
  decide +kernel
theorem c5734tr_closed : every (GhostNGram.checkLocal c5734M c5734S 1) c5734tr.values = true := by
  decide +kernel
theorem c5734t_closed : every (GhostNGram.checkLocal c5734M c5734S 1) c5734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5734tl c5734tr (by decide +kernel) c5734tl_closed c5734tr_closed
noncomputable def c5734 : VerifiedNonhalting4 := ⟨c5734M,
  GhostNGram.check_neverHalts c5734M c5734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5734t_closed)⟩
noncomputable def c5735M : Machine 4 := unpackMachine4 23083391497
noncomputable def c5735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337cfc00c3c3033f00f1
noncomputable def c5735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0f8cfef3fbff20fcb3f23fcb03e
noncomputable def c5735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5735tl c5735tr
noncomputable def c5735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5735t⟩
theorem c5735tl_closed : every (GhostNGram.checkLocal c5735M c5735S 1) c5735tl.values = true := by
  decide +kernel
theorem c5735tr_closed : every (GhostNGram.checkLocal c5735M c5735S 1) c5735tr.values = true := by
  decide +kernel
theorem c5735t_closed : every (GhostNGram.checkLocal c5735M c5735S 1) c5735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5735tl c5735tr (by decide +kernel) c5735tl_closed c5735tr_closed
noncomputable def c5735 : VerifiedNonhalting4 := ⟨c5735M,
  GhostNGram.check_neverHalts c5735M c5735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5735t_closed)⟩
noncomputable def c5736M : Machine 4 := unpackMachine4 23083463497
noncomputable def c5736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0fbc320fc8cfe33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c5736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5736t⟩
theorem c5736t_closed : every (GhostNGram.checkLocal c5736M c5736S 1) c5736t.values = true := by
  decide +kernel
noncomputable def c5736 : VerifiedNonhalting4 := ⟨c5736M,
  GhostNGram.check_neverHalts c5736M c5736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5736t_closed)⟩
noncomputable def c5737M : Machine 4 := unpackMachine4 23083471497
noncomputable def c5737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3f0fcbc3e33f8cfdf3f4cfc00c3c3003c7c32
noncomputable def c5737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5737t⟩
theorem c5737t_closed : every (GhostNGram.checkLocal c5737M c5737S 1) c5737t.values = true := by
  decide +kernel
noncomputable def c5737 : VerifiedNonhalting4 := ⟨c5737M,
  GhostNGram.check_neverHalts c5737M c5737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5737t_closed)⟩
noncomputable def c5738M : Machine 4 := unpackMachine4 23083479497
noncomputable def c5738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3f0fcbc3e33f8cfdf3f4cfc00c3c3003c7c32
noncomputable def c5738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5738t⟩
theorem c5738t_closed : every (GhostNGram.checkLocal c5738M c5738S 1) c5738t.values = true := by
  decide +kernel
noncomputable def c5738 : VerifiedNonhalting4 := ⟨c5738M,
  GhostNGram.check_neverHalts c5738M c5738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5738t_closed)⟩
noncomputable def c5739M : Machine 4 := unpackMachine4 23083495497
noncomputable def c5739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f133f7cfd0ff0ffc00c3c3033f3ffc
noncomputable def c5739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffffbc3f33fc3fef0f8cfef3f8ffe
noncomputable def c5739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5739tl c5739tr
noncomputable def c5739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5739t⟩
theorem c5739tl_closed : every (GhostNGram.checkLocal c5739M c5739S 1) c5739tl.values = true := by
  decide +kernel
theorem c5739tr_closed : every (GhostNGram.checkLocal c5739M c5739S 1) c5739tr.values = true := by
  decide +kernel
theorem c5739t_closed : every (GhostNGram.checkLocal c5739M c5739S 1) c5739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5739tl c5739tr (by decide +kernel) c5739tl_closed c5739tr_closed
noncomputable def c5739 : VerifiedNonhalting4 := ⟨c5739M,
  GhostNGram.check_neverHalts c5739M c5739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5739t_closed)⟩
noncomputable def c5740M : Machine 4 := unpackMachine4 23083503497
noncomputable def c5740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3ff00f100c3c3033f03f1
noncomputable def c5740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcff33fbcfef0c83f2f0f8ffe
noncomputable def c5740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5740tl c5740tr
noncomputable def c5740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5740t⟩
theorem c5740tl_closed : every (GhostNGram.checkLocal c5740M c5740S 1) c5740tl.values = true := by
  decide +kernel
theorem c5740tr_closed : every (GhostNGram.checkLocal c5740M c5740S 1) c5740tr.values = true := by
  decide +kernel
theorem c5740t_closed : every (GhostNGram.checkLocal c5740M c5740S 1) c5740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5740tl c5740tr (by decide +kernel) c5740tl_closed c5740tr_closed
noncomputable def c5740 : VerifiedNonhalting4 := ⟨c5740M,
  GhostNGram.check_neverHalts c5740M c5740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5740t_closed)⟩
noncomputable def c5741M : Machine 4 := unpackMachine4 23083511497
noncomputable def c5741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3ffbffef3fbc3e33f83fef0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c5741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5741t⟩
theorem c5741t_closed : every (GhostNGram.checkLocal c5741M c5741S 1) c5741t.values = true := by
  decide +kernel
noncomputable def c5741 : VerifiedNonhalting4 := ⟨c5741M,
  GhostNGram.check_neverHalts c5741M c5741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5741t_closed)⟩
noncomputable def c5742M : Machine 4 := unpackMachine4 23083519497
noncomputable def c5742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcfdf0c83f23ff00f100c3c3033f0cfd
noncomputable def c5742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffffef3f83fe3ffbc3f
noncomputable def c5742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5742tl c5742tr
noncomputable def c5742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5742t⟩
theorem c5742tl_closed : every (GhostNGram.checkLocal c5742M c5742S 1) c5742tl.values = true := by
  decide +kernel
theorem c5742tr_closed : every (GhostNGram.checkLocal c5742M c5742S 1) c5742tr.values = true := by
  decide +kernel
theorem c5742t_closed : every (GhostNGram.checkLocal c5742M c5742S 1) c5742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5742tl c5742tr (by decide +kernel) c5742tl_closed c5742tr_closed
noncomputable def c5742 : VerifiedNonhalting4 := ⟨c5742M,
  GhostNGram.check_neverHalts c5742M c5742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5742t_closed)⟩
noncomputable def c5743M : Machine 4 := unpackMachine4 23086567497
noncomputable def c5743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33fbc3f03c403033f03f2
noncomputable def c5743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5743t⟩
theorem c5743t_closed : every (GhostNGram.checkLocal c5743M c5743S 1) c5743t.values = true := by
  decide +kernel
noncomputable def c5743 : VerifiedNonhalting4 := ⟨c5743M,
  GhostNGram.check_neverHalts c5743M c5743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5743t_closed)⟩
noncomputable def c5744M : Machine 4 := unpackMachine4 23092967497
noncomputable def c5744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f0ff8ffe33fc3f203c43f10ff00300fc0cfc3ff0cfe
noncomputable def c5744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5744t⟩
theorem c5744t_closed : every (GhostNGram.checkLocal c5744M c5744S 1) c5744t.values = true := by
  decide +kernel
noncomputable def c5744 : VerifiedNonhalting4 := ⟨c5744M,
  GhostNGram.check_neverHalts c5744M c5744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5744t_closed)⟩
noncomputable def c5745M : Machine 4 := unpackMachine4 23096175497
noncomputable def c5745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f10f343fc00c00fc33f0ffc
noncomputable def c5745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f33f83fe3ffbc3f
noncomputable def c5745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c5745tl c5745tr
noncomputable def c5745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5745t⟩
theorem c5745tl_closed : every (GhostNGram.checkLocal c5745M c5745S 1) c5745tl.values = true := by
  decide +kernel
theorem c5745tr_closed : every (GhostNGram.checkLocal c5745M c5745S 1) c5745tr.values = true := by
  decide +kernel
theorem c5745t_closed : every (GhostNGram.checkLocal c5745M c5745S 1) c5745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c5745tl c5745tr (by decide +kernel) c5745tl_closed c5745tr_closed
noncomputable def c5745 : VerifiedNonhalting4 := ⟨c5745M,
  GhostNGram.check_neverHalts c5745M c5745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5745t_closed)⟩
noncomputable def c5746M : Machine 4 := unpackMachine4 23096191497
noncomputable def c5746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3ff8cfe0ffbc3f0fc83f10f34ffc00c0cfc03c40fe
noncomputable def c5746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5746t⟩
theorem c5746t_closed : every (GhostNGram.checkLocal c5746M c5746S 1) c5746t.values = true := by
  decide +kernel
noncomputable def c5746 : VerifiedNonhalting4 := ⟨c5746M,
  GhostNGram.check_neverHalts c5746M c5746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5746t_closed)⟩
noncomputable def c5747M : Machine 4 := unpackMachine4 23096199497
noncomputable def c5747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccfef0fc3cd00c0cfc03c43f2
noncomputable def c5747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5747t⟩
theorem c5747t_closed : every (GhostNGram.checkLocal c5747M c5747S 1) c5747t.values = true := by
  decide +kernel
noncomputable def c5747 : VerifiedNonhalting4 := ⟨c5747M,
  GhostNGram.check_neverHalts c5747M c5747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5747t_closed)⟩
noncomputable def c5748M : Machine 4 := unpackMachine4 23096215497
noncomputable def c5748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33f8ffefcfc0f10f34cfc00c03303ff03f2
noncomputable def c5748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5748t⟩
theorem c5748t_closed : every (GhostNGram.checkLocal c5748M c5748S 1) c5748t.values = true := by
  decide +kernel
noncomputable def c5748 : VerifiedNonhalting4 := ⟨c5748M,
  GhostNGram.check_neverHalts c5748M c5748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5748t_closed)⟩
noncomputable def c5749M : Machine 4 := unpackMachine4 23096231497
noncomputable def c5749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3ff83f233fbc3f0f34ffc03c4ff000c0cf033f0332
noncomputable def c5749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5749t⟩
theorem c5749t_closed : every (GhostNGram.checkLocal c5749M c5749S 1) c5749t.values = true := by
  decide +kernel
noncomputable def c5749 : VerifiedNonhalting4 := ⟨c5749M,
  GhostNGram.check_neverHalts c5749M c5749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5749t_closed)⟩
noncomputable def c5750M : Machine 4 := unpackMachine4 23096255497
noncomputable def c5750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8cfe03c403033f03fd
noncomputable def c5750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5750t⟩
theorem c5750t_closed : every (GhostNGram.checkLocal c5750M c5750S 1) c5750t.values = true := by
  decide +kernel
noncomputable def c5750 : VerifiedNonhalting4 := ⟨c5750M,
  GhostNGram.check_neverHalts c5750M c5750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5750t_closed)⟩
noncomputable def c5751M : Machine 4 := unpackMachine4 23096263497
noncomputable def c5751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3f0fc8ffdfff4cfef3f7c3d33f7c3100c0cfc03c43fd
noncomputable def c5751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5751t⟩
theorem c5751t_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751t.values = true := by
  decide +kernel
noncomputable def c5751 : VerifiedNonhalting4 := ⟨c5751M,
  GhostNGram.check_neverHalts c5751M c5751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5751t_closed)⟩
noncomputable def c5752M : Machine 4 := unpackMachine4 23096271497
noncomputable def c5752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8cfe03c403033f03fd
noncomputable def c5752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5752t⟩
theorem c5752t_closed : every (GhostNGram.checkLocal c5752M c5752S 1) c5752t.values = true := by
  decide +kernel
noncomputable def c5752 : VerifiedNonhalting4 := ⟨c5752M,
  GhostNGram.check_neverHalts c5752M c5752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5752t_closed)⟩
noncomputable def c5753M : Machine 4 := unpackMachine4 23096279497
noncomputable def c5753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fc3fe3ff8cff0fc83f10ff4ffc00c0cfc03c4cfe
noncomputable def c5753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5753t⟩
theorem c5753t_closed : every (GhostNGram.checkLocal c5753M c5753S 1) c5753t.values = true := by
  decide +kernel
noncomputable def c5753 : VerifiedNonhalting4 := ⟨c5753M,
  GhostNGram.check_neverHalts c5753M c5753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5753t_closed)⟩
noncomputable def c5754M : Machine 4 := unpackMachine4 23096295497
noncomputable def c5754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe0fc8cfef0fc0f10fc4cfc00c03f03ff03fd
noncomputable def c5754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5754t⟩
theorem c5754t_closed : every (GhostNGram.checkLocal c5754M c5754S 1) c5754t.values = true := by
  decide +kernel
noncomputable def c5754 : VerifiedNonhalting4 := ⟨c5754M,
  GhostNGram.check_neverHalts c5754M c5754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5754t_closed)⟩
noncomputable def c5755M : Machine 4 := unpackMachine4 23096303497
noncomputable def c5755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33f8ffef0fc3f10ff4ffc00c0cfc03c43f2
noncomputable def c5755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5755t⟩
theorem c5755t_closed : every (GhostNGram.checkLocal c5755M c5755S 1) c5755t.values = true := by
  decide +kernel
noncomputable def c5755 : VerifiedNonhalting4 := ⟨c5755M,
  GhostNGram.check_neverHalts c5755M c5755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5755t_closed)⟩
noncomputable def c5756M : Machine 4 := unpackMachine4 23096311497
noncomputable def c5756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffccfe3ffbc3f03c43fd00c0cfc3ff03f2
noncomputable def c5756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5756t⟩
theorem c5756t_closed : every (GhostNGram.checkLocal c5756M c5756S 1) c5756t.values = true := by
  decide +kernel
noncomputable def c5756 : VerifiedNonhalting4 := ⟨c5756M,
  GhostNGram.check_neverHalts c5756M c5756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5756t_closed)⟩
noncomputable def c5757M : Machine 4 := unpackMachine4 23099367497
noncomputable def c5757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3fe3ffbc3f03c43f200c0cfc3ff0cfe
noncomputable def c5757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5757t⟩
theorem c5757t_closed : every (GhostNGram.checkLocal c5757M c5757S 1) c5757t.values = true := by
  decide +kernel
noncomputable def c5757 : VerifiedNonhalting4 := ⟨c5757M,
  GhostNGram.check_neverHalts c5757M c5757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5757t_closed)⟩
noncomputable def c5758M : Machine 4 := unpackMachine4 23102567497
noncomputable def c5758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fffffcffef0ffcff03c43f200c0cfc3ff0cfe
noncomputable def c5758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5758t⟩
theorem c5758t_closed : every (GhostNGram.checkLocal c5758M c5758S 1) c5758t.values = true := by
  decide +kernel
noncomputable def c5758 : VerifiedNonhalting4 := ⟨c5758M,
  GhostNGram.check_neverHalts c5758M c5758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5758t_closed)⟩
noncomputable def c5759M : Machine 4 := unpackMachine4 24385767497
noncomputable def c5759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3c303c43f20ff003003f0cfc3ff0c3f
noncomputable def c5759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5759t⟩
theorem c5759t_closed : every (GhostNGram.checkLocal c5759M c5759S 1) c5759t.values = true := by
  decide +kernel
noncomputable def c5759 : VerifiedNonhalting4 := ⟨c5759M,
  GhostNGram.check_neverHalts c5759M c5759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5759t_closed)⟩
noncomputable def c5760M : Machine 4 := unpackMachine4 24449775497
noncomputable def c5760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34cf2c0c40f10334cfc0ff3c3c00c003c03f0ffc
noncomputable def c5760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc030fc8c030f0c0ff
noncomputable def c5760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c5760tl c5760tr
noncomputable def c5760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5760t⟩
theorem c5760tl_closed : every (GhostNGram.checkLocal c5760M c5760S 1) c5760tl.values = true := by
  decide +kernel
theorem c5760tr_closed : every (GhostNGram.checkLocal c5760M c5760S 1) c5760tr.values = true := by
  decide +kernel
theorem c5760t_closed : every (GhostNGram.checkLocal c5760M c5760S 1) c5760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c5760tl c5760tr (by decide +kernel) c5760tl_closed c5760tr_closed
noncomputable def c5760 : VerifiedNonhalting4 := ⟨c5760M,
  GhostNGram.check_neverHalts c5760M c5760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5760t_closed)⟩
noncomputable def c5761M : Machine 4 := unpackMachine4 24449815497
noncomputable def c5761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fff3ff3fc3f203343cd3ff00300cc0cfc03c43c3
noncomputable def c5761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5761t⟩
theorem c5761t_closed : every (GhostNGram.checkLocal c5761M c5761S 1) c5761t.values = true := by
  decide +kernel
noncomputable def c5761 : VerifiedNonhalting4 := ⟨c5761M,
  GhostNGram.check_neverHalts c5761M c5761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5761t_closed)⟩
noncomputable def c5762M : Machine 4 := unpackMachine4 24449831497
noncomputable def c5762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340f10334cfc00c0cf03fc0ffc
noncomputable def c5762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fc83c3f0ffcff
noncomputable def c5762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5762tl c5762tr
noncomputable def c5762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5762t⟩
theorem c5762tl_closed : every (GhostNGram.checkLocal c5762M c5762S 1) c5762tl.values = true := by
  decide +kernel
theorem c5762tr_closed : every (GhostNGram.checkLocal c5762M c5762S 1) c5762tr.values = true := by
  decide +kernel
theorem c5762t_closed : every (GhostNGram.checkLocal c5762M c5762S 1) c5762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5762tl c5762tr (by decide +kernel) c5762tl_closed c5762tr_closed
noncomputable def c5762 : VerifiedNonhalting4 := ⟨c5762M,
  GhostNGram.check_neverHalts c5762M c5762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5762t_closed)⟩
noncomputable def c5763M : Machine 4 := unpackMachine4 24449895497
noncomputable def c5763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0f0fc3ff3fc3fd0fc40fd3ff00300fc0cfc03c43f2
noncomputable def c5763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5763t⟩
theorem c5763t_closed : every (GhostNGram.checkLocal c5763M c5763S 1) c5763t.values = true := by
  decide +kernel
noncomputable def c5763 : VerifiedNonhalting4 := ⟨c5763M,
  GhostNGram.check_neverHalts c5763M c5763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5763t_closed)⟩
noncomputable def c5764M : Machine 4 := unpackMachine4 24449903497
noncomputable def c5764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3c3f0ffcff0ff43f103f4ffc00c0cfc03c43f2
noncomputable def c5764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5764t⟩
theorem c5764t_closed : every (GhostNGram.checkLocal c5764M c5764S 1) c5764t.values = true := by
  decide +kernel
noncomputable def c5764 : VerifiedNonhalting4 := ⟨c5764M,
  GhostNGram.check_neverHalts c5764M c5764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5764t_closed)⟩
noncomputable def c5765M : Machine 4 := unpackMachine4 24532967497
noncomputable def c5765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fff3ff3fc3ce0fc80ce3ff00300cc0cfc03c43c3
noncomputable def c5765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5765t⟩
theorem c5765t_closed : every (GhostNGram.checkLocal c5765M c5765S 1) c5765t.values = true := by
  decide +kernel
noncomputable def c5765 : VerifiedNonhalting4 := ⟨c5765M,
  GhostNGram.check_neverHalts c5765M c5765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5765t_closed)⟩
noncomputable def c5766M : Machine 4 := unpackMachine4 24542567497
noncomputable def c5766t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc0fc33c0fc30ff00fc803ce000c030fc003c40f03
noncomputable def c5766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c5766t⟩
theorem c5766t_closed : every (GhostNGram.checkLocal c5766M c5766S 2) c5766t.values = true := by
  decide +kernel
noncomputable def c5766 : VerifiedNonhalting4 := ⟨c5766M,
  GhostNGram.check_neverHalts c5766M c5766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5766t_closed)⟩
noncomputable def c5767M : Machine 4 := unpackMachine4 24548967497
noncomputable def c5767t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff03f0cf03f0c3fc03f2000c030fc003c403fe
noncomputable def c5767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c5767t⟩
theorem c5767t_closed : every (GhostNGram.checkLocal c5767M c5767S 2) c5767t.values = true := by
  decide +kernel
noncomputable def c5767 : VerifiedNonhalting4 := ⟨c5767M,
  GhostNGram.check_neverHalts c5767M c5767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5767t_closed)⟩
noncomputable def c5768M : Machine 4 := unpackMachine4 24558567497
noncomputable def c5768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3c303f83fe03c403033f0ffc0fc8c3f
noncomputable def c5768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5768t⟩
theorem c5768t_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768t.values = true := by
  decide +kernel
noncomputable def c5768 : VerifiedNonhalting4 := ⟨c5768M,
  GhostNGram.check_neverHalts c5768M c5768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5768t_closed)⟩
noncomputable def c5769M : Machine 4 := unpackMachine4 24564967497
noncomputable def c5769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0f0fc3ff3fc0fe0fc43f23ff00300fc0cfc03c43fe
noncomputable def c5769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5769t⟩
theorem c5769t_closed : every (GhostNGram.checkLocal c5769M c5769S 1) c5769t.values = true := by
  decide +kernel
noncomputable def c5769 : VerifiedNonhalting4 := ⟨c5769M,
  GhostNGram.check_neverHalts c5769M c5769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5769t_closed)⟩
noncomputable def c5770M : Machine 4 := unpackMachine4 24568167497
noncomputable def c5770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3c3f0ffcff03f83f10fc8ffc00c0cfc03c43fe
noncomputable def c5770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5770t⟩
theorem c5770t_closed : every (GhostNGram.checkLocal c5770M c5770S 1) c5770t.values = true := by
  decide +kernel
noncomputable def c5770 : VerifiedNonhalting4 := ⟨c5770M,
  GhostNGram.check_neverHalts c5770M c5770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5770t_closed)⟩
noncomputable def c5771M : Machine 4 := unpackMachine4 24571367497
noncomputable def c5771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0ff83f203f8ffc00c0cfc03c43c3
noncomputable def c5771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5771t⟩
theorem c5771t_closed : every (GhostNGram.checkLocal c5771M c5771S 1) c5771t.values = true := by
  decide +kernel
noncomputable def c5771 : VerifiedNonhalting4 := ⟨c5771M,
  GhostNGram.check_neverHalts c5771M c5771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5771t_closed)⟩
noncomputable def c5772M : Machine 4 := unpackMachine4 24574567497
noncomputable def c5772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0ff83f203f8ffc00c0cfc03c43c3
noncomputable def c5772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5772t⟩
theorem c5772t_closed : every (GhostNGram.checkLocal c5772M c5772S 1) c5772t.values = true := by
  decide +kernel
noncomputable def c5772 : VerifiedNonhalting4 := ⟨c5772M,
  GhostNGram.check_neverHalts c5772M c5772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5772t_closed)⟩
noncomputable def c5773M : Machine 4 := unpackMachine4 24705767497
noncomputable def c5773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ff0f0c0f10fc8cfc00c03303ff3c3f
noncomputable def c5773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5773t⟩
theorem c5773t_closed : every (GhostNGram.checkLocal c5773M c5773S 1) c5773t.values = true := by
  decide +kernel
noncomputable def c5773 : VerifiedNonhalting4 := ⟨c5773M,
  GhostNGram.check_neverHalts c5773M c5773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5773t_closed)⟩
noncomputable def c5774M : Machine 4 := unpackMachine4 24769783497
noncomputable def c5774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0f3c00c0c3cf0f3f3c
noncomputable def c5774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df0370f10cc733103c73f1
noncomputable def c5774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c5774tll c5774tlr
noncomputable def c5774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3ffcbc03fc0c3f203c8cf2f3c8ff2
noncomputable def c5774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffff0fc3ffcffcff
noncomputable def c5774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c5774trl c5774trr
noncomputable def c5774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c5774tl c5774tr
noncomputable def c5774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5774t⟩
theorem c5774tll_closed : every (GhostNGram.checkLocal c5774M c5774S 1) c5774tll.values = true := by
  decide +kernel
theorem c5774tlr_closed : every (GhostNGram.checkLocal c5774M c5774S 1) c5774tlr.values = true := by
  decide +kernel
theorem c5774tl_closed : every (GhostNGram.checkLocal c5774M c5774S 1) c5774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c5774tll c5774tlr (by decide +kernel) c5774tll_closed c5774tlr_closed
theorem c5774trl_closed : every (GhostNGram.checkLocal c5774M c5774S 1) c5774trl.values = true := by
  decide +kernel
theorem c5774trr_closed : every (GhostNGram.checkLocal c5774M c5774S 1) c5774trr.values = true := by
  decide +kernel
theorem c5774tr_closed : every (GhostNGram.checkLocal c5774M c5774S 1) c5774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c5774trl c5774trr (by decide +kernel) c5774trl_closed c5774trr_closed
theorem c5774t_closed : every (GhostNGram.checkLocal c5774M c5774S 1) c5774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c5774tl c5774tr (by decide +kernel) c5774tl_closed c5774tr_closed
noncomputable def c5774 : VerifiedNonhalting4 := ⟨c5774M,
  GhostNGram.check_neverHalts c5774M c5774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5774t_closed)⟩
noncomputable def c5775M : Machine 4 := unpackMachine4 24769791497
noncomputable def c5775tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040003ee82810532bfbfb70eccffefedc0533ffbfb70ecc816fedc053205bfb70003bee8894000000006000038003894000efbca250eccafefedc
noncomputable def c5775tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e2000163c000016fb9f01d8b7df3a80767df7cea0000b7dd00c0005e453820028b7df32800000653820000fbca874003befa64500017414e0800a7df7cca
noncomputable def c5775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66003585) c5775tll c5775tlr
noncomputable def c5775trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe002df1c078adf7d4ba67abfffefd99efffffbfa67bffffefd99e817ffbfa67a05ffefd99e800bfbf01e3f7df48c003fdf7933a67a002fefd99eaffffbf
noncomputable def c5775trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xeccffff7f70533fffdfdc14c817f7f73b32bffdfdc14cafff7f701d9ffbef9c00a7fefbe70001f7de54c0762fefbe70028bfbef9cecc817f7f7
noncomputable def c5775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32478559563) c5775trl c5775trr
noncomputable def c5775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32394673443) c5775tl c5775tr
noncomputable def c5775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x7fff5ffe05ffefbadf77de5ffbd7f7816f0016fba00018000), (unpackWindows 6 3 5 0x14c9d99002803b00038000), c5775t⟩
theorem c5775tll_closed : every (GhostNGram.checkLocal c5775M c5775S 2) c5775tll.values = true := by
  decide +kernel
theorem c5775tlr_closed : every (GhostNGram.checkLocal c5775M c5775S 2) c5775tlr.values = true := by
  decide +kernel
theorem c5775tl_closed : every (GhostNGram.checkLocal c5775M c5775S 2) c5775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66003585) c5775tll c5775tlr (by decide +kernel) c5775tll_closed c5775tlr_closed
theorem c5775trl_closed : every (GhostNGram.checkLocal c5775M c5775S 2) c5775trl.values = true := by
  decide +kernel
theorem c5775trr_closed : every (GhostNGram.checkLocal c5775M c5775S 2) c5775trr.values = true := by
  decide +kernel
theorem c5775tr_closed : every (GhostNGram.checkLocal c5775M c5775S 2) c5775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32478559563) c5775trl c5775trr (by decide +kernel) c5775trl_closed c5775trr_closed
theorem c5775t_closed : every (GhostNGram.checkLocal c5775M c5775S 2) c5775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32394673443) c5775tl c5775tr (by decide +kernel) c5775tl_closed c5775tr_closed
noncomputable def c5775 : VerifiedNonhalting4 := ⟨c5775M,
  GhostNGram.check_neverHalts c5775M c5775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5775t_closed)⟩
noncomputable def c5776M : Machine 4 := unpackMachine4 24769815497
noncomputable def c5776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc8c0d03c400d3c34cfc3ff0c3c00c003c3cf0331
noncomputable def c5776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3c3ff0ff03f00cf03f30fc3f
noncomputable def c5776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c5776tl c5776tr
noncomputable def c5776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5776t⟩
theorem c5776tl_closed : every (GhostNGram.checkLocal c5776M c5776S 1) c5776tl.values = true := by
  decide +kernel
theorem c5776tr_closed : every (GhostNGram.checkLocal c5776M c5776S 1) c5776tr.values = true := by
  decide +kernel
theorem c5776t_closed : every (GhostNGram.checkLocal c5776M c5776S 1) c5776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c5776tl c5776tr (by decide +kernel) c5776tl_closed c5776tr_closed
noncomputable def c5776 : VerifiedNonhalting4 := ⟨c5776M,
  GhostNGram.check_neverHalts c5776M c5776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5776t_closed)⟩
noncomputable def c5777M : Machine 4 := unpackMachine4 24769823497
noncomputable def c5777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340f203c400d3034ffc00c4f3c00c0c3c33f0331
noncomputable def c5777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffffc3f0ffcc3f00ff030f0ff3f
noncomputable def c5777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5777tl c5777tr
noncomputable def c5777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5777t⟩
theorem c5777tl_closed : every (GhostNGram.checkLocal c5777M c5777S 1) c5777tl.values = true := by
  decide +kernel
theorem c5777tr_closed : every (GhostNGram.checkLocal c5777M c5777S 1) c5777tr.values = true := by
  decide +kernel
theorem c5777t_closed : every (GhostNGram.checkLocal c5777M c5777S 1) c5777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5777tl c5777tr (by decide +kernel) c5777tl_closed c5777tr_closed
noncomputable def c5777 : VerifiedNonhalting4 := ⟨c5777M,
  GhostNGram.check_neverHalts c5777M c5777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5777t_closed)⟩
noncomputable def c5778M : Machine 4 := unpackMachine4 24769839497
noncomputable def c5778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbc033034f0d03c8ffc0cc4f3c00c0c3c33f00f1
noncomputable def c5778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc03ff0fc3c3030fcc3ff0ff3f
noncomputable def c5778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c5778tl c5778tr
noncomputable def c5778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5778t⟩
theorem c5778tl_closed : every (GhostNGram.checkLocal c5778M c5778S 1) c5778tl.values = true := by
  decide +kernel
theorem c5778tr_closed : every (GhostNGram.checkLocal c5778M c5778S 1) c5778tr.values = true := by
  decide +kernel
theorem c5778t_closed : every (GhostNGram.checkLocal c5778M c5778S 1) c5778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c5778tl c5778tr (by decide +kernel) c5778tl_closed c5778tr_closed
noncomputable def c5778 : VerifiedNonhalting4 := ⟨c5778M,
  GhostNGram.check_neverHalts c5778M c5778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5778t_closed)⟩
noncomputable def c5779M : Machine 4 := unpackMachine4 24769855497
noncomputable def c5779tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c5779tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f4331f3f0ffcfff00f1
noncomputable def c5779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c5779tll c5779tlr
noncomputable def c5779trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc30fcbc03fc0fffd33f7cfd3ff40f2
noncomputable def c5779trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffff0fc3ffcffcff
noncomputable def c5779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c5779trl c5779trr
noncomputable def c5779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c5779tl c5779tr
noncomputable def c5779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5779t⟩
theorem c5779tll_closed : every (GhostNGram.checkLocal c5779M c5779S 1) c5779tll.values = true := by
  decide +kernel
theorem c5779tlr_closed : every (GhostNGram.checkLocal c5779M c5779S 1) c5779tlr.values = true := by
  decide +kernel
theorem c5779tl_closed : every (GhostNGram.checkLocal c5779M c5779S 1) c5779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c5779tll c5779tlr (by decide +kernel) c5779tll_closed c5779tlr_closed
theorem c5779trl_closed : every (GhostNGram.checkLocal c5779M c5779S 1) c5779trl.values = true := by
  decide +kernel
theorem c5779trr_closed : every (GhostNGram.checkLocal c5779M c5779S 1) c5779trr.values = true := by
  decide +kernel
theorem c5779tr_closed : every (GhostNGram.checkLocal c5779M c5779S 1) c5779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c5779trl c5779trr (by decide +kernel) c5779trl_closed c5779trr_closed
theorem c5779t_closed : every (GhostNGram.checkLocal c5779M c5779S 1) c5779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c5779tl c5779tr (by decide +kernel) c5779tl_closed c5779tr_closed
noncomputable def c5779 : VerifiedNonhalting4 := ⟨c5779M,
  GhostNGram.check_neverHalts c5779M c5779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5779t_closed)⟩
noncomputable def c5780M : Machine 4 := unpackMachine4 24769871497
noncomputable def c5780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc8f3c300fc83f3d033c8f3f203cc7f3fcffff030fc000c03f3cfc3f000f1
noncomputable def c5780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3fff00ffcf0fffc3fff03f3ff0cf03f0c3fc33ff
noncomputable def c5780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4035) c5780tl c5780tr
noncomputable def c5780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c5780t⟩
theorem c5780tl_closed : every (GhostNGram.checkLocal c5780M c5780S 2) c5780tl.values = true := by
  decide +kernel
theorem c5780tr_closed : every (GhostNGram.checkLocal c5780M c5780S 2) c5780tr.values = true := by
  decide +kernel
theorem c5780t_closed : every (GhostNGram.checkLocal c5780M c5780S 2) c5780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4035) c5780tl c5780tr (by decide +kernel) c5780tl_closed c5780tr_closed
noncomputable def c5780 : VerifiedNonhalting4 := ⟨c5780M,
  GhostNGram.check_neverHalts c5780M c5780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5780t_closed)⟩
noncomputable def c5781M : Machine 4 := unpackMachine4 24769879497
noncomputable def c5781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc80f130f4f3d33f0ffc00c0c3c3cf0331
noncomputable def c5781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffff0fc3ffc0fcc30f0ff3f
noncomputable def c5781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c5781tl c5781tr
noncomputable def c5781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5781t⟩
theorem c5781tl_closed : every (GhostNGram.checkLocal c5781M c5781S 1) c5781tl.values = true := by
  decide +kernel
theorem c5781tr_closed : every (GhostNGram.checkLocal c5781M c5781S 1) c5781tr.values = true := by
  decide +kernel
theorem c5781t_closed : every (GhostNGram.checkLocal c5781M c5781S 1) c5781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c5781tl c5781tr (by decide +kernel) c5781tl_closed c5781tr_closed
noncomputable def c5781 : VerifiedNonhalting4 := ⟨c5781M,
  GhostNGram.check_neverHalts c5781M c5781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5781t_closed)⟩
noncomputable def c5782M : Machine 4 := unpackMachine4 24769895497
noncomputable def c5782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2f00cf3d03c4c3d03c8cfc3ff0f3c00c0c3c03f0331
noncomputable def c5782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cfffc3f30c3c330fff3f
noncomputable def c5782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c5782tl c5782tr
noncomputable def c5782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5782t⟩
theorem c5782tl_closed : every (GhostNGram.checkLocal c5782M c5782S 1) c5782tl.values = true := by
  decide +kernel
theorem c5782tr_closed : every (GhostNGram.checkLocal c5782M c5782S 1) c5782tr.values = true := by
  decide +kernel
theorem c5782t_closed : every (GhostNGram.checkLocal c5782M c5782S 1) c5782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c5782tl c5782tr (by decide +kernel) c5782tl_closed c5782tr_closed
noncomputable def c5782 : VerifiedNonhalting4 := ⟨c5782M,
  GhostNGram.check_neverHalts c5782M c5782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5782t_closed)⟩
noncomputable def c5783M : Machine 4 := unpackMachine4 24769903497
noncomputable def c5783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f40f20fc4c3d3cf4ffc0cc4f3c00c0c3c33f00f1
noncomputable def c5783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffffc3f0ffcc3f00ff030f0ff3f
noncomputable def c5783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5783tl c5783tr
noncomputable def c5783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5783t⟩
theorem c5783tl_closed : every (GhostNGram.checkLocal c5783M c5783S 1) c5783tl.values = true := by
  decide +kernel
theorem c5783tr_closed : every (GhostNGram.checkLocal c5783M c5783S 1) c5783tr.values = true := by
  decide +kernel
theorem c5783t_closed : every (GhostNGram.checkLocal c5783M c5783S 1) c5783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5783tl c5783tr (by decide +kernel) c5783tl_closed c5783tr_closed
noncomputable def c5783 : VerifiedNonhalting4 := ⟨c5783M,
  GhostNGram.check_neverHalts c5783M c5783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5783t_closed)⟩
noncomputable def c5784M : Machine 4 := unpackMachine4 24769919497
noncomputable def c5784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbc0330f4f3d03c8ffc0cc4f3c00c0c3c33f00f1
noncomputable def c5784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0fff3ff30c3c3ff0c0ff
noncomputable def c5784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c5784tl c5784tr
noncomputable def c5784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5784t⟩
theorem c5784tl_closed : every (GhostNGram.checkLocal c5784M c5784S 1) c5784tl.values = true := by
  decide +kernel
theorem c5784tr_closed : every (GhostNGram.checkLocal c5784M c5784S 1) c5784tr.values = true := by
  decide +kernel
theorem c5784t_closed : every (GhostNGram.checkLocal c5784M c5784S 1) c5784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c5784tl c5784tr (by decide +kernel) c5784tl_closed c5784tr_closed
noncomputable def c5784 : VerifiedNonhalting4 := ⟨c5784M,
  GhostNGram.check_neverHalts c5784M c5784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5784t_closed)⟩
noncomputable def c5785M : Machine 4 := unpackMachine4 24833775497
noncomputable def c5785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8ffc03c43cd03f0cfc00c0cf03fc03fc
noncomputable def c5785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cc3ff0fccff
noncomputable def c5785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5785tl c5785tr
noncomputable def c5785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5785t⟩
theorem c5785tl_closed : every (GhostNGram.checkLocal c5785M c5785S 1) c5785tl.values = true := by
  decide +kernel
theorem c5785tr_closed : every (GhostNGram.checkLocal c5785M c5785S 1) c5785tr.values = true := by
  decide +kernel
theorem c5785t_closed : every (GhostNGram.checkLocal c5785M c5785S 1) c5785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5785tl c5785tr (by decide +kernel) c5785tl_closed c5785tr_closed
noncomputable def c5785 : VerifiedNonhalting4 := ⟨c5785M,
  GhostNGram.check_neverHalts c5785M c5785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5785t_closed)⟩
noncomputable def c5786M : Machine 4 := unpackMachine4 24833799497
noncomputable def c5786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80f10f34cfc00c0cf03fc0ffc
noncomputable def c5786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3f03ffcff
noncomputable def c5786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5786tl c5786tr
noncomputable def c5786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5786t⟩
theorem c5786tl_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786tl.values = true := by
  decide +kernel
theorem c5786tr_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786tr.values = true := by
  decide +kernel
theorem c5786t_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5786tl c5786tr (by decide +kernel) c5786tl_closed c5786tr_closed
noncomputable def c5786 : VerifiedNonhalting4 := ⟨c5786M,
  GhostNGram.check_neverHalts c5786M c5786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5786t_closed)⟩
noncomputable def c5787M : Machine 4 := unpackMachine4 24833815497
noncomputable def c5787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff00f10f34ff000c033033c0cfc
noncomputable def c5787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3ffcffcff
noncomputable def c5787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5787tl c5787tr
noncomputable def c5787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5787t⟩
theorem c5787tl_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787tl.values = true := by
  decide +kernel
theorem c5787tr_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787tr.values = true := by
  decide +kernel
theorem c5787t_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5787tl c5787tr (by decide +kernel) c5787tl_closed c5787tr_closed
noncomputable def c5787 : VerifiedNonhalting4 := ⟨c5787M,
  GhostNGram.check_neverHalts c5787M c5787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5787t_closed)⟩
noncomputable def c5788M : Machine 4 := unpackMachine4 24833831497
noncomputable def c5788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0f0fc3ff3fc33203c43cd33f003033c0ff03ff03f2
noncomputable def c5788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5788t⟩
theorem c5788t_closed : every (GhostNGram.checkLocal c5788M c5788S 1) c5788t.values = true := by
  decide +kernel
noncomputable def c5788 : VerifiedNonhalting4 := ⟨c5788M,
  GhostNGram.check_neverHalts c5788M c5788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5788t_closed)⟩
noncomputable def c5789M : Machine 4 := unpackMachine4 24833839497
noncomputable def c5789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd00c8ffc03c40cd33c0ff000c0c303cc0cfc
noncomputable def c5789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3f0fc83030f0ccff
noncomputable def c5789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5789tl c5789tr
noncomputable def c5789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5789t⟩
theorem c5789tl_closed : every (GhostNGram.checkLocal c5789M c5789S 1) c5789tl.values = true := by
  decide +kernel
theorem c5789tr_closed : every (GhostNGram.checkLocal c5789M c5789S 1) c5789tr.values = true := by
  decide +kernel
theorem c5789t_closed : every (GhostNGram.checkLocal c5789M c5789S 1) c5789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5789tl c5789tr (by decide +kernel) c5789tl_closed c5789tr_closed
noncomputable def c5789 : VerifiedNonhalting4 := ⟨c5789M,
  GhostNGram.check_neverHalts c5789M c5789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5789t_closed)⟩
noncomputable def c5790M : Machine 4 := unpackMachine4 24833855497
noncomputable def c5790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0f0fc3ff3fc33203c43fd33f003033c0ff03ff03f2
noncomputable def c5790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5790t⟩
theorem c5790t_closed : every (GhostNGram.checkLocal c5790M c5790S 1) c5790t.values = true := by
  decide +kernel
noncomputable def c5790 : VerifiedNonhalting4 := ⟨c5790M,
  GhostNGram.check_neverHalts c5790M c5790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5790t_closed)⟩
noncomputable def c5791M : Machine 4 := unpackMachine4 24833879497
noncomputable def c5791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0f0fc3ff3fc33203c43fd33f003033c0ff03ff03f2
noncomputable def c5791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5791t⟩
theorem c5791t_closed : every (GhostNGram.checkLocal c5791M c5791S 1) c5791t.values = true := by
  decide +kernel
noncomputable def c5791 : VerifiedNonhalting4 := ⟨c5791M,
  GhostNGram.check_neverHalts c5791M c5791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5791t_closed)⟩
noncomputable def c5792M : Machine 4 := unpackMachine4 24833895497
noncomputable def c5792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3ff00f10fc4ff000c0cf00fc0cfc
noncomputable def c5792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fc83c3f0ffcff
noncomputable def c5792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5792tl c5792tr
noncomputable def c5792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5792t⟩
theorem c5792tl_closed : every (GhostNGram.checkLocal c5792M c5792S 1) c5792tl.values = true := by
  decide +kernel
theorem c5792tr_closed : every (GhostNGram.checkLocal c5792M c5792S 1) c5792tr.values = true := by
  decide +kernel
theorem c5792t_closed : every (GhostNGram.checkLocal c5792M c5792S 1) c5792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5792tl c5792tr (by decide +kernel) c5792tl_closed c5792tr_closed
noncomputable def c5792 : VerifiedNonhalting4 := ⟨c5792M,
  GhostNGram.check_neverHalts c5792M c5792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5792t_closed)⟩
noncomputable def c5793M : Machine 4 := unpackMachine4 24833903497
noncomputable def c5793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40f10fc4cfc00c0cf03fc0ffc
noncomputable def c5793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fc83c3f0ffcff
noncomputable def c5793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5793tl c5793tr
noncomputable def c5793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5793t⟩
theorem c5793tl_closed : every (GhostNGram.checkLocal c5793M c5793S 1) c5793tl.values = true := by
  decide +kernel
theorem c5793tr_closed : every (GhostNGram.checkLocal c5793M c5793S 1) c5793tr.values = true := by
  decide +kernel
theorem c5793t_closed : every (GhostNGram.checkLocal c5793M c5793S 1) c5793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5793tl c5793tr (by decide +kernel) c5793tl_closed c5793tr_closed
noncomputable def c5793 : VerifiedNonhalting4 := ⟨c5793M,
  GhostNGram.check_neverHalts c5793M c5793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5793t_closed)⟩
noncomputable def c5794M : Machine 4 := unpackMachine4 24833911497
noncomputable def c5794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0f0fc3ff3fc33203c43fd33f003033c0ff03ff03f2
noncomputable def c5794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5794t⟩
theorem c5794t_closed : every (GhostNGram.checkLocal c5794M c5794S 1) c5794t.values = true := by
  decide +kernel
noncomputable def c5794 : VerifiedNonhalting4 := ⟨c5794M,
  GhostNGram.check_neverHalts c5794M c5794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5794t_closed)⟩
noncomputable def c5795M : Machine 4 := unpackMachine4 24833919497
noncomputable def c5795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0f0fc3ff3fc33203c43fd33f003033c0ff03ff03f2
noncomputable def c5795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5795t⟩
theorem c5795t_closed : every (GhostNGram.checkLocal c5795M c5795S 1) c5795t.values = true := by
  decide +kernel
noncomputable def c5795 : VerifiedNonhalting4 := ⟨c5795M,
  GhostNGram.check_neverHalts c5795M c5795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5795t_closed)⟩
noncomputable def c5796M : Machine 4 := unpackMachine4 25025767497
noncomputable def c5796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f20fccffc00c0cfc03c7c3f
noncomputable def c5796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5796t⟩
theorem c5796t_closed : every (GhostNGram.checkLocal c5796M c5796S 1) c5796t.values = true := by
  decide +kernel
noncomputable def c5796 : VerifiedNonhalting4 := ⟨c5796M,
  GhostNGram.check_neverHalts c5796M c5796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5796t_closed)⟩
noncomputable def c5797M : Machine 4 := unpackMachine4 25089839497
noncomputable def c5797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccccd3f343f203c4c0d00c0cfc3ff0f0d
noncomputable def c5797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f00ffc3f0cfccff
noncomputable def c5797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c5797tl c5797tr
noncomputable def c5797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5797t⟩
theorem c5797tl_closed : every (GhostNGram.checkLocal c5797M c5797S 1) c5797tl.values = true := by
  decide +kernel
theorem c5797tr_closed : every (GhostNGram.checkLocal c5797M c5797S 1) c5797tr.values = true := by
  decide +kernel
theorem c5797t_closed : every (GhostNGram.checkLocal c5797M c5797S 1) c5797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c5797tl c5797tr (by decide +kernel) c5797tl_closed c5797tr_closed
noncomputable def c5797 : VerifiedNonhalting4 := ⟨c5797M,
  GhostNGram.check_neverHalts c5797M c5797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5797t_closed)⟩
noncomputable def c5798M : Machine 4 := unpackMachine4 25089855497
noncomputable def c5798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33c0fc33fd0fff403f23cff0fffc000c030fc3c3f000f1
noncomputable def c5798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c5798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c5798tl c5798tr
noncomputable def c5798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c5798t⟩
theorem c5798tl_closed : every (GhostNGram.checkLocal c5798M c5798S 2) c5798tl.values = true := by
  decide +kernel
theorem c5798tr_closed : every (GhostNGram.checkLocal c5798M c5798S 2) c5798tr.values = true := by
  decide +kernel
theorem c5798t_closed : every (GhostNGram.checkLocal c5798M c5798S 2) c5798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c5798tl c5798tr (by decide +kernel) c5798tl_closed c5798tr_closed
noncomputable def c5798 : VerifiedNonhalting4 := ⟨c5798M,
  GhostNGram.check_neverHalts c5798M c5798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5798t_closed)⟩
noncomputable def c5799M : Machine 4 := unpackMachine4 25089879497
noncomputable def c5799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0fc8cfd3ff4ffc00c0cfc03c43f3
noncomputable def c5799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5799t⟩
theorem c5799t_closed : every (GhostNGram.checkLocal c5799M c5799S 1) c5799t.values = true := by
  decide +kernel
noncomputable def c5799 : VerifiedNonhalting4 := ⟨c5799M,
  GhostNGram.check_neverHalts c5799M c5799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5799t_closed)⟩
noncomputable def c5800M : Machine 4 := unpackMachine4 25089895497
noncomputable def c5800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3ff40f133f43fc00c0cfc3ff03f2
noncomputable def c5800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5800t⟩
theorem c5800t_closed : every (GhostNGram.checkLocal c5800M c5800S 1) c5800t.values = true := by
  decide +kernel
noncomputable def c5800 : VerifiedNonhalting4 := ⟨c5800M,
  GhostNGram.check_neverHalts c5800M c5800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5800t_closed)⟩
noncomputable def c5801M : Machine 4 := unpackMachine4 25089903497
noncomputable def c5801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcffd33f43fd03c403033f0ffc0fc43f2
noncomputable def c5801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5801t⟩
theorem c5801t_closed : every (GhostNGram.checkLocal c5801M c5801S 1) c5801t.values = true := by
  decide +kernel
noncomputable def c5801 : VerifiedNonhalting4 := ⟨c5801M,
  GhostNGram.check_neverHalts c5801M c5801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5801t_closed)⟩
noncomputable def c5802M : Machine 4 := unpackMachine4 25089919497
noncomputable def c5802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0fc8cfd3ff4ffc00c0cfc03c43f3
noncomputable def c5802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5802t⟩
theorem c5802t_closed : every (GhostNGram.checkLocal c5802M c5802S 1) c5802t.values = true := by
  decide +kernel
noncomputable def c5802 : VerifiedNonhalting4 := ⟨c5802M,
  GhostNGram.check_neverHalts c5802M c5802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5802t_closed)⟩
noncomputable def c5803M : Machine 4 := unpackMachine4 25182567497
noncomputable def c5803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0e3338fce03c43f200c0cfc3ff0c0e
noncomputable def c5803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f00ffc3f0cfccff
noncomputable def c5803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c5803tl c5803tr
noncomputable def c5803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5803t⟩
theorem c5803tl_closed : every (GhostNGram.checkLocal c5803M c5803S 1) c5803tl.values = true := by
  decide +kernel
theorem c5803tr_closed : every (GhostNGram.checkLocal c5803M c5803S 1) c5803tr.values = true := by
  decide +kernel
theorem c5803t_closed : every (GhostNGram.checkLocal c5803M c5803S 1) c5803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c5803tl c5803tr (by decide +kernel) c5803tl_closed c5803tr_closed
noncomputable def c5803 : VerifiedNonhalting4 := ⟨c5803M,
  GhostNGram.check_neverHalts c5803M c5803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5803t_closed)⟩
noncomputable def c5804M : Machine 4 := unpackMachine4 25188967497
noncomputable def c5804tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33c0fc03f20cff83ffe3cff0fffc000c030fc3c3f000f1
noncomputable def c5804tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c5804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c5804tl c5804tr
noncomputable def c5804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c5804t⟩
theorem c5804tl_closed : every (GhostNGram.checkLocal c5804M c5804S 2) c5804tl.values = true := by
  decide +kernel
theorem c5804tr_closed : every (GhostNGram.checkLocal c5804M c5804S 2) c5804tr.values = true := by
  decide +kernel
theorem c5804t_closed : every (GhostNGram.checkLocal c5804M c5804S 2) c5804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c5804tl c5804tr (by decide +kernel) c5804tl_closed c5804tr_closed
noncomputable def c5804 : VerifiedNonhalting4 := ⟨c5804M,
  GhostNGram.check_neverHalts c5804M c5804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5804t_closed)⟩
noncomputable def c5805M : Machine 4 := unpackMachine4 25198567497
noncomputable def c5805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3ff83f233f8ffc00c0cfc03c43f3
noncomputable def c5805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5805t⟩
theorem c5805t_closed : every (GhostNGram.checkLocal c5805M c5805S 1) c5805t.values = true := by
  decide +kernel
noncomputable def c5805 : VerifiedNonhalting4 := ⟨c5805M,
  GhostNGram.check_neverHalts c5805M c5805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5805t_closed)⟩
noncomputable def c5806M : Machine 4 := unpackMachine4 25204967497
noncomputable def c5806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff33f80f10fc83fc00c0cfc3ff0ffe
noncomputable def c5806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5806t⟩
theorem c5806t_closed : every (GhostNGram.checkLocal c5806M c5806S 1) c5806t.values = true := by
  decide +kernel
noncomputable def c5806 : VerifiedNonhalting4 := ⟨c5806M,
  GhostNGram.check_neverHalts c5806M c5806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5806t_closed)⟩
noncomputable def c5807M : Machine 4 := unpackMachine4 25211367497
noncomputable def c5807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff0ff83f233f8ffc00c0cfc03c4ffe
noncomputable def c5807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5807t⟩
theorem c5807t_closed : every (GhostNGram.checkLocal c5807M c5807S 1) c5807t.values = true := by
  decide +kernel
noncomputable def c5807 : VerifiedNonhalting4 := ⟨c5807M,
  GhostNGram.check_neverHalts c5807M c5807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5807t_closed)⟩
noncomputable def c5808M : Machine 4 := unpackMachine4 25214567497
noncomputable def c5808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3ff83f233f8ffc00c0cfc03c43f3
noncomputable def c5808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5808t⟩
theorem c5808t_closed : every (GhostNGram.checkLocal c5808M c5808S 1) c5808t.values = true := by
  decide +kernel
noncomputable def c5808 : VerifiedNonhalting4 := ⟨c5808M,
  GhostNGram.check_neverHalts c5808M c5808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5808t_closed)⟩
noncomputable def c5809M : Machine 4 := unpackMachine4 25345767497
noncomputable def c5809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0fc80f10fc4cfc00c03f03ff03f3
noncomputable def c5809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5809t⟩
theorem c5809t_closed : every (GhostNGram.checkLocal c5809M c5809S 1) c5809t.values = true := by
  decide +kernel
noncomputable def c5809 : VerifiedNonhalting4 := ⟨c5809M,
  GhostNGram.check_neverHalts c5809M c5809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5809t_closed)⟩
noncomputable def c5810M : Machine 4 := unpackMachine4 25409767497
noncomputable def c5810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffc3f10fc8ffc00c0cfc03c43f3
noncomputable def c5810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5810t⟩
theorem c5810t_closed : every (GhostNGram.checkLocal c5810M c5810S 1) c5810t.values = true := by
  decide +kernel
noncomputable def c5810 : VerifiedNonhalting4 := ⟨c5810M,
  GhostNGram.check_neverHalts c5810M c5810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5810t_closed)⟩
noncomputable def c5811M : Machine 4 := unpackMachine4 25473767497
noncomputable def c5811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f20fccffc00c0cfc03c7c3f
noncomputable def c5811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5811t⟩
theorem c5811t_closed : every (GhostNGram.checkLocal c5811M c5811S 1) c5811t.values = true := by
  decide +kernel
noncomputable def c5811 : VerifiedNonhalting4 := ⟨c5811M,
  GhostNGram.check_neverHalts c5811M c5811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5811t_closed)⟩
noncomputable def c5812M : Machine 4 := unpackMachine4 1294591557
noncomputable def c5812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fc80ce03c403033f03cd
noncomputable def c5812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5812t⟩
theorem c5812t_closed : every (GhostNGram.checkLocal c5812M c5812S 1) c5812t.values = true := by
  decide +kernel
noncomputable def c5812 : VerifiedNonhalting4 := ⟨c5812M,
  GhostNGram.check_neverHalts c5812M c5812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5812t_closed)⟩
noncomputable def c5813M : Machine 4 := unpackMachine4 7694591557
noncomputable def c5813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fc80ce03c403033f03cd
noncomputable def c5813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5813t⟩
theorem c5813t_closed : every (GhostNGram.checkLocal c5813M c5813S 1) c5813t.values = true := by
  decide +kernel
noncomputable def c5813 : VerifiedNonhalting4 := ⟨c5813M,
  GhostNGram.check_neverHalts c5813M c5813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5813t_closed)⟩
noncomputable def c5814M : Machine 4 := unpackMachine4 15374591557
noncomputable def c5814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f203380f100c0cfc30c43cd
noncomputable def c5814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5814t⟩
theorem c5814t_closed : every (GhostNGram.checkLocal c5814M c5814S 1) c5814t.values = true := by
  decide +kernel
noncomputable def c5814 : VerifiedNonhalting4 := ⟨c5814M,
  GhostNGram.check_neverHalts c5814M c5814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5814t_closed)⟩
noncomputable def c5815M : Machine 4 := unpackMachine4 20494591557
noncomputable def c5815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f383f2033803f0fc4ffc03c43f000c00f033f03cd
noncomputable def c5815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5815t⟩
theorem c5815t_closed : every (GhostNGram.checkLocal c5815M c5815S 1) c5815t.values = true := by
  decide +kernel
noncomputable def c5815 : VerifiedNonhalting4 := ⟨c5815M,
  GhostNGram.check_neverHalts c5815M c5815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5815t_closed)⟩
noncomputable def c5816M : Machine 4 := unpackMachine4 21774591557
noncomputable def c5816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0fc80ce03c403033f03cd
noncomputable def c5816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5816t⟩
theorem c5816t_closed : every (GhostNGram.checkLocal c5816M c5816S 1) c5816t.values = true := by
  decide +kernel
noncomputable def c5816 : VerifiedNonhalting4 := ⟨c5816M,
  GhostNGram.check_neverHalts c5816M c5816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5816t_closed)⟩
noncomputable def c5817M : Machine 4 := unpackMachine4 1326591557
noncomputable def c5817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf0fc80fe0ff80f133c703c00c303033f03cd
noncomputable def c5817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5817t⟩
theorem c5817t_closed : every (GhostNGram.checkLocal c5817M c5817S 1) c5817t.values = true := by
  decide +kernel
noncomputable def c5817 : VerifiedNonhalting4 := ⟨c5817M,
  GhostNGram.check_neverHalts c5817M c5817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5817t_closed)⟩
noncomputable def c5818M : Machine 4 := unpackMachine4 7726591557
noncomputable def c5818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3f203f80f100c003c33f03cd
noncomputable def c5818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5818t⟩
theorem c5818t_closed : every (GhostNGram.checkLocal c5818M c5818S 1) c5818t.values = true := by
  decide +kernel
noncomputable def c5818 : VerifiedNonhalting4 := ⟨c5818M,
  GhostNGram.check_neverHalts c5818M c5818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5818t_closed)⟩
noncomputable def c5819M : Machine 4 := unpackMachine4 15406591557
noncomputable def c5819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0fe33fbcfe03c43cd00c0cfcf0c43f2
noncomputable def c5819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5819t⟩
theorem c5819t_closed : every (GhostNGram.checkLocal c5819M c5819S 1) c5819t.values = true := by
  decide +kernel
noncomputable def c5819 : VerifiedNonhalting4 := ⟨c5819M,
  GhostNGram.check_neverHalts c5819M c5819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5819t_closed)⟩
noncomputable def c5820M : Machine 4 := unpackMachine4 20526591557
noncomputable def c5820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ff83f203f8c3f0fc4ffc03c4cfc00c00fc0ff03cd
noncomputable def c5820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5820t⟩
theorem c5820t_closed : every (GhostNGram.checkLocal c5820M c5820S 1) c5820t.values = true := by
  decide +kernel
noncomputable def c5820 : VerifiedNonhalting4 := ⟨c5820M,
  GhostNGram.check_neverHalts c5820M c5820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5820t_closed)⟩
noncomputable def c5821M : Machine 4 := unpackMachine4 23086591557
noncomputable def c5821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0fc80fe03c403033f03cd
noncomputable def c5821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5821t⟩
theorem c5821t_closed : every (GhostNGram.checkLocal c5821M c5821S 1) c5821t.values = true := by
  decide +kernel
noncomputable def c5821 : VerifiedNonhalting4 := ⟨c5821M,
  GhostNGram.check_neverHalts c5821M c5821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5821t_closed)⟩
noncomputable def c5822M : Machine 4 := unpackMachine4 2753799557
noncomputable def c5822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf000c00f03c83cd00c83f2003403103c4c3c00c0c3033f00cd
noncomputable def c5822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5822t⟩
theorem c5822t_closed : every (GhostNGram.checkLocal c5822M c5822S 1) c5822t.values = true := by
  decide +kernel
noncomputable def c5822 : VerifiedNonhalting4 := ⟨c5822M,
  GhostNGram.check_neverHalts c5822M c5822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5822t_closed)⟩
noncomputable def c5823M : Machine 4 := unpackMachine4 3393799557
noncomputable def c5823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340cdc3c400dc337cfc00c4c3c00c3c3033f00f1
noncomputable def c5823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf00cc00fc03c3f2cfc80f23f34c32c3c8ff2
noncomputable def c5823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5823tl c5823tr
noncomputable def c5823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5823t⟩
theorem c5823tl_closed : every (GhostNGram.checkLocal c5823M c5823S 1) c5823tl.values = true := by
  decide +kernel
theorem c5823tr_closed : every (GhostNGram.checkLocal c5823M c5823S 1) c5823tr.values = true := by
  decide +kernel
theorem c5823t_closed : every (GhostNGram.checkLocal c5823M c5823S 1) c5823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5823tl c5823tr (by decide +kernel) c5823tl_closed c5823tr_closed
noncomputable def c5823 : VerifiedNonhalting4 := ⟨c5823M,
  GhostNGram.check_neverHalts c5823M c5823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5823t_closed)⟩
noncomputable def c5824M : Machine 4 := unpackMachine4 3848199557
noncomputable def c5824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf0fc803203c800e033403103c4c3c00c0c3033f03cd
noncomputable def c5824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5824t⟩
theorem c5824t_closed : every (GhostNGram.checkLocal c5824M c5824S 1) c5824t.values = true := by
  decide +kernel
noncomputable def c5824 : VerifiedNonhalting4 := ⟨c5824M,
  GhostNGram.check_neverHalts c5824M c5824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5824t_closed)⟩
noncomputable def c5825M : Machine 4 := unpackMachine4 5313799557
noncomputable def c5825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0320fc800303c40cd00c0c3033f03cd
noncomputable def c5825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5825t⟩
theorem c5825t_closed : every (GhostNGram.checkLocal c5825M c5825S 1) c5825t.values = true := by
  decide +kernel
noncomputable def c5825 : VerifiedNonhalting4 := ⟨c5825M,
  GhostNGram.check_neverHalts c5825M c5825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5825t_closed)⟩
noncomputable def c5826M : Machine 4 := unpackMachine4 5953799557
noncomputable def c5826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc3c4ccd0f37cfc00c3c3033f00f1
noncomputable def c5826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf003f00f033cff230c83f2cfc8033
noncomputable def c5826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5826tl c5826tr
noncomputable def c5826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5826t⟩
theorem c5826tl_closed : every (GhostNGram.checkLocal c5826M c5826S 1) c5826tl.values = true := by
  decide +kernel
theorem c5826tr_closed : every (GhostNGram.checkLocal c5826M c5826S 1) c5826tr.values = true := by
  decide +kernel
theorem c5826t_closed : every (GhostNGram.checkLocal c5826M c5826S 1) c5826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5826tl c5826tr (by decide +kernel) c5826tl_closed c5826tr_closed
noncomputable def c5826 : VerifiedNonhalting4 := ⟨c5826M,
  GhostNGram.check_neverHalts c5826M c5826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5826t_closed)⟩
noncomputable def c5827M : Machine 4 := unpackMachine4 15425799557
noncomputable def c5827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ffcfc8fcd0fc8ff20f370f13037cfc00c0cfc03c73cd
noncomputable def c5827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5827t⟩
theorem c5827t_closed : every (GhostNGram.checkLocal c5827M c5827S 1) c5827t.values = true := by
  decide +kernel
noncomputable def c5827 : VerifiedNonhalting4 := ⟨c5827M,
  GhostNGram.check_neverHalts c5827M c5827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5827t_closed)⟩
noncomputable def c5828M : Machine 4 := unpackMachine4 15617799557
noncomputable def c5828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff00303fcff20fcb3f2000f3cd30343cd03c403033f3cfcc3c4fcd
noncomputable def c5828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5828t⟩
theorem c5828t_closed : every (GhostNGram.checkLocal c5828M c5828S 1) c5828t.values = true := by
  decide +kernel
noncomputable def c5828 : VerifiedNonhalting4 := ⟨c5828M,
  GhostNGram.check_neverHalts c5828M c5828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5828t_closed)⟩
noncomputable def c5829M : Machine 4 := unpackMachine4 16257799557
noncomputable def c5829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd30343cdcf340f100c0cfcf3f30f1
noncomputable def c5829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30cfc3303ffff20fcb3f23fcb033
noncomputable def c5829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5829tl c5829tr
noncomputable def c5829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5829t⟩
theorem c5829tl_closed : every (GhostNGram.checkLocal c5829M c5829S 1) c5829tl.values = true := by
  decide +kernel
theorem c5829tr_closed : every (GhostNGram.checkLocal c5829M c5829S 1) c5829tr.values = true := by
  decide +kernel
theorem c5829t_closed : every (GhostNGram.checkLocal c5829M c5829S 1) c5829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5829tl c5829tr (by decide +kernel) c5829tl_closed c5829tr_closed
noncomputable def c5829 : VerifiedNonhalting4 := ⟨c5829M,
  GhostNGram.check_neverHalts c5829M c5829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5829t_closed)⟩
noncomputable def c5830M : Machine 4 := unpackMachine4 16385799557
noncomputable def c5830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f343f2c0cc0f100c0cf033f0c0d
noncomputable def c5830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5830t⟩
theorem c5830t_closed : every (GhostNGram.checkLocal c5830M c5830S 1) c5830t.values = true := by
  decide +kernel
noncomputable def c5830 : VerifiedNonhalting4 := ⟨c5830M,
  GhostNGram.check_neverHalts c5830M c5830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5830t_closed)⟩
noncomputable def c5831M : Machine 4 := unpackMachine4 16648199557
noncomputable def c5831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f1c3c4ccd33f3cfc00c3c30f0f3031
noncomputable def c5831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0ec0fc0ff0fcb3f23f34c3233c8ff2
noncomputable def c5831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5831tl c5831tr
noncomputable def c5831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5831t⟩
theorem c5831tl_closed : every (GhostNGram.checkLocal c5831M c5831S 1) c5831tl.values = true := by
  decide +kernel
theorem c5831tr_closed : every (GhostNGram.checkLocal c5831M c5831S 1) c5831tr.values = true := by
  decide +kernel
theorem c5831t_closed : every (GhostNGram.checkLocal c5831M c5831S 1) c5831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5831tl c5831tr (by decide +kernel) c5831tl_closed c5831tr_closed
noncomputable def c5831 : VerifiedNonhalting4 := ⟨c5831M,
  GhostNGram.check_neverHalts c5831M c5831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5831t_closed)⟩
noncomputable def c5832M : Machine 4 := unpackMachine4 18113799557
noncomputable def c5832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f340cdc3343cdf3f00f100c0c3033f30f1
noncomputable def c5832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffc0300fcc3f3fcbff2c0c83f2cfc8c03
noncomputable def c5832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5832tl c5832tr
noncomputable def c5832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5832t⟩
theorem c5832tl_closed : every (GhostNGram.checkLocal c5832M c5832S 1) c5832tl.values = true := by
  decide +kernel
theorem c5832tr_closed : every (GhostNGram.checkLocal c5832M c5832S 1) c5832tr.values = true := by
  decide +kernel
theorem c5832t_closed : every (GhostNGram.checkLocal c5832M c5832S 1) c5832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5832tl c5832tr (by decide +kernel) c5832tl_closed c5832tr_closed
noncomputable def c5832 : VerifiedNonhalting4 := ⟨c5832M,
  GhostNGram.check_neverHalts c5832M c5832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5832t_closed)⟩
noncomputable def c5833M : Machine 4 := unpackMachine4 18305799557
noncomputable def c5833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc030fc8c0300fc0f10334c3c00c003c33f03cd
noncomputable def c5833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5833t⟩
theorem c5833t_closed : every (GhostNGram.checkLocal c5833M c5833S 1) c5833t.values = true := by
  decide +kernel
noncomputable def c5833 : VerifiedNonhalting4 := ⟨c5833M,
  GhostNGram.check_neverHalts c5833M c5833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5833t_closed)⟩
noncomputable def c5834M : Machine 4 := unpackMachine4 18753799557
noncomputable def c5834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34ccdf3343cdf3f00f100c3c3033f30f1
noncomputable def c5834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffc33c0fcc3f3fcbff2f0c83f2cfc8c33
noncomputable def c5834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5834tl c5834tr
noncomputable def c5834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5834t⟩
theorem c5834tl_closed : every (GhostNGram.checkLocal c5834M c5834S 1) c5834tl.values = true := by
  decide +kernel
theorem c5834tr_closed : every (GhostNGram.checkLocal c5834M c5834S 1) c5834tr.values = true := by
  decide +kernel
theorem c5834t_closed : every (GhostNGram.checkLocal c5834M c5834S 1) c5834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5834tl c5834tr (by decide +kernel) c5834tl_closed c5834tr_closed
noncomputable def c5834 : VerifiedNonhalting4 := ⟨c5834M,
  GhostNGram.check_neverHalts c5834M c5834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5834t_closed)⟩
noncomputable def c5835M : Machine 4 := unpackMachine4 18945799557
noncomputable def c5835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc3cd00c0cfc03c43f2
noncomputable def c5835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5835t⟩
theorem c5835t_closed : every (GhostNGram.checkLocal c5835M c5835S 1) c5835t.values = true := by
  decide +kernel
noncomputable def c5835 : VerifiedNonhalting4 := ⟨c5835M,
  GhostNGram.check_neverHalts c5835M c5835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5835t_closed)⟩
noncomputable def c5836M : Machine 4 := unpackMachine4 2113839557
noncomputable def c5836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3c3c00c00f00fc0cfc
noncomputable def c5836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cff20ccccf233343cd3f343f2
noncomputable def c5836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5836tl c5836tr
noncomputable def c5836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5836t⟩
theorem c5836tl_closed : every (GhostNGram.checkLocal c5836M c5836S 1) c5836tl.values = true := by
  decide +kernel
theorem c5836tr_closed : every (GhostNGram.checkLocal c5836M c5836S 1) c5836tr.values = true := by
  decide +kernel
theorem c5836t_closed : every (GhostNGram.checkLocal c5836M c5836S 1) c5836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5836tl c5836tr (by decide +kernel) c5836tl_closed c5836tr_closed
noncomputable def c5836 : VerifiedNonhalting4 := ⟨c5836M,
  GhostNGram.check_neverHalts c5836M c5836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5836t_closed)⟩
noncomputable def c5837M : Machine 4 := unpackMachine4 8513839557
noncomputable def c5837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cff20ccccf20f34fcd0fc80f13ff3ffc33f0030f0f3f3cf3f0ccd
noncomputable def c5837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5837t⟩
theorem c5837t_closed : every (GhostNGram.checkLocal c5837M c5837S 1) c5837t.values = true := by
  decide +kernel
noncomputable def c5837 : VerifiedNonhalting4 := ⟨c5837M,
  GhostNGram.check_neverHalts c5837M c5837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5837t_closed)⟩
noncomputable def c5838M : Machine 4 := unpackMachine4 9793839557
noncomputable def c5838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cfc3ff3ffc3cf3f3c00c0c3cf0f0cfc
noncomputable def c5838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c3f23fc83333f340f20334ccd0f34cf2
noncomputable def c5838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5838tl c5838tr
noncomputable def c5838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5838t⟩
theorem c5838tl_closed : every (GhostNGram.checkLocal c5838M c5838S 1) c5838tl.values = true := by
  decide +kernel
theorem c5838tr_closed : every (GhostNGram.checkLocal c5838M c5838S 1) c5838tr.values = true := by
  decide +kernel
theorem c5838t_closed : every (GhostNGram.checkLocal c5838M c5838S 1) c5838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5838tl c5838tr (by decide +kernel) c5838tl_closed c5838tr_closed
noncomputable def c5838 : VerifiedNonhalting4 := ⟨c5838M,
  GhostNGram.check_neverHalts c5838M c5838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5838t_closed)⟩
noncomputable def c5839M : Machine 4 := unpackMachine4 11073839557
noncomputable def c5839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc3ff3ffcf0f3f3c00c0c303cc0cfc
noncomputable def c5839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0fc8ff20ccc03233343cd3f34cf2
noncomputable def c5839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c5839tl c5839tr
noncomputable def c5839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5839t⟩
theorem c5839tl_closed : every (GhostNGram.checkLocal c5839M c5839S 1) c5839tl.values = true := by
  decide +kernel
theorem c5839tr_closed : every (GhostNGram.checkLocal c5839M c5839S 1) c5839tr.values = true := by
  decide +kernel
theorem c5839t_closed : every (GhostNGram.checkLocal c5839M c5839S 1) c5839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c5839tl c5839tr (by decide +kernel) c5839tl_closed c5839tr_closed
noncomputable def c5839 : VerifiedNonhalting4 := ⟨c5839M,
  GhostNGram.check_neverHalts c5839M c5839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5839t_closed)⟩
noncomputable def c5840M : Machine 4 := unpackMachine4 21313839557
noncomputable def c5840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3f3c00c00f0f0f0cfc
noncomputable def c5840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff20ccccf233343cd3f343f2
noncomputable def c5840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5840tl c5840tr
noncomputable def c5840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5840t⟩
theorem c5840tl_closed : every (GhostNGram.checkLocal c5840M c5840S 1) c5840tl.values = true := by
  decide +kernel
theorem c5840tr_closed : every (GhostNGram.checkLocal c5840M c5840S 1) c5840tr.values = true := by
  decide +kernel
theorem c5840t_closed : every (GhostNGram.checkLocal c5840M c5840S 1) c5840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5840tl c5840tr (by decide +kernel) c5840tl_closed c5840tr_closed
noncomputable def c5840 : VerifiedNonhalting4 := ⟨c5840M,
  GhostNGram.check_neverHalts c5840M c5840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5840t_closed)⟩
noncomputable def c5841M : Machine 4 := unpackMachine4 22593839557
noncomputable def c5841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcff20ccccf20f34fcd0fc80f13ff3ffc33f0030f0f3f3cf3f0ccd
noncomputable def c5841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5841t⟩
theorem c5841t_closed : every (GhostNGram.checkLocal c5841M c5841S 1) c5841t.values = true := by
  decide +kernel
noncomputable def c5841 : VerifiedNonhalting4 := ⟨c5841M,
  GhostNGram.check_neverHalts c5841M c5841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5841t_closed)⟩
noncomputable def c5842M : Machine 4 := unpackMachine4 23873839557
noncomputable def c5842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc3ff3ffc3cf3f3c00c0c3cf0f0cfc
noncomputable def c5842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0fc8ff20ccc0f233343cd3f34cf2
noncomputable def c5842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c5842tl c5842tr
noncomputable def c5842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5842t⟩
theorem c5842tl_closed : every (GhostNGram.checkLocal c5842M c5842S 1) c5842tl.values = true := by
  decide +kernel
theorem c5842tr_closed : every (GhostNGram.checkLocal c5842M c5842S 1) c5842tr.values = true := by
  decide +kernel
theorem c5842t_closed : every (GhostNGram.checkLocal c5842M c5842S 1) c5842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c5842tl c5842tr (by decide +kernel) c5842tl_closed c5842tr_closed
noncomputable def c5842 : VerifiedNonhalting4 := ⟨c5842M,
  GhostNGram.check_neverHalts c5842M c5842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5842t_closed)⟩
noncomputable def c5843M : Machine 4 := unpackMachine4 8577839557
noncomputable def c5843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c3cd03c40cd33f003030f0f3c3ff03f2
noncomputable def c5843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5843t⟩
theorem c5843t_closed : every (GhostNGram.checkLocal c5843M c5843S 1) c5843t.values = true := by
  decide +kernel
noncomputable def c5843 : VerifiedNonhalting4 := ⟨c5843M,
  GhostNGram.check_neverHalts c5843M c5843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5843t_closed)⟩
noncomputable def c5844M : Machine 4 := unpackMachine4 9857839557
noncomputable def c5844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f13034f0d33f0ffc00c0c3c3cf0031
noncomputable def c5844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf33ccff303c83f20ccc00f
noncomputable def c5844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5844tl c5844tr
noncomputable def c5844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5844t⟩
theorem c5844tl_closed : every (GhostNGram.checkLocal c5844M c5844S 1) c5844tl.values = true := by
  decide +kernel
theorem c5844tr_closed : every (GhostNGram.checkLocal c5844M c5844S 1) c5844tr.values = true := by
  decide +kernel
theorem c5844t_closed : every (GhostNGram.checkLocal c5844M c5844S 1) c5844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5844tl c5844tr (by decide +kernel) c5844tl_closed c5844tr_closed
noncomputable def c5844 : VerifiedNonhalting4 := ⟨c5844M,
  GhostNGram.check_neverHalts c5844M c5844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5844t_closed)⟩
noncomputable def c5845M : Machine 4 := unpackMachine4 21377839557
noncomputable def c5845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3cd0fc8ffc00c0cfc03c4333
noncomputable def c5845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5845t⟩
theorem c5845t_closed : every (GhostNGram.checkLocal c5845M c5845S 1) c5845t.values = true := by
  decide +kernel
noncomputable def c5845 : VerifiedNonhalting4 := ⟨c5845M,
  GhostNGram.check_neverHalts c5845M c5845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5845t_closed)⟩
noncomputable def c5846M : Machine 4 := unpackMachine4 22657839557
noncomputable def c5846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3f33ccff30cfc3f20f34fcd03c403033f0ffc3334333
noncomputable def c5846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5846t⟩
theorem c5846t_closed : every (GhostNGram.checkLocal c5846M c5846S 1) c5846t.values = true := by
  decide +kernel
noncomputable def c5846 : VerifiedNonhalting4 := ⟨c5846M,
  GhostNGram.check_neverHalts c5846M c5846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5846t_closed)⟩
noncomputable def c5847M : Machine 4 := unpackMachine4 3854663557
noncomputable def c5847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c3103c4cfc00c0c30f3f30f1
noncomputable def c5847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33b00f3fcbff233380320fc8ffd0ff73fdfff73f2
noncomputable def c5847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5847tl c5847tr
noncomputable def c5847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5847t⟩
theorem c5847tl_closed : every (GhostNGram.checkLocal c5847M c5847S 1) c5847tl.values = true := by
  decide +kernel
theorem c5847tr_closed : every (GhostNGram.checkLocal c5847M c5847S 1) c5847tr.values = true := by
  decide +kernel
theorem c5847t_closed : every (GhostNGram.checkLocal c5847M c5847S 1) c5847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5847tl c5847tr (by decide +kernel) c5847tl_closed c5847tr_closed
noncomputable def c5847 : VerifiedNonhalting4 := ⟨c5847M,
  GhostNGram.check_neverHalts c5847M c5847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5847t_closed)⟩
noncomputable def c5848M : Machine 4 := unpackMachine4 16654663557
noncomputable def c5848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff70f1f0f4cfdf3f3c3100c3c3033f00f1
noncomputable def c5848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffff2333bcce0fcb3f23ff7ffd30c8ff2
noncomputable def c5848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c5848tl c5848tr
noncomputable def c5848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5848t⟩
theorem c5848tl_closed : every (GhostNGram.checkLocal c5848M c5848S 1) c5848tl.values = true := by
  decide +kernel
theorem c5848tr_closed : every (GhostNGram.checkLocal c5848M c5848S 1) c5848tr.values = true := by
  decide +kernel
theorem c5848t_closed : every (GhostNGram.checkLocal c5848M c5848S 1) c5848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c5848tl c5848tr (by decide +kernel) c5848tl_closed c5848tr_closed
noncomputable def c5848 : VerifiedNonhalting4 := ⟨c5848M,
  GhostNGram.check_neverHalts c5848M c5848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5848t_closed)⟩
noncomputable def c5849M : Machine 4 := unpackMachine4 2590663557
noncomputable def c5849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfdf0c40f100c0cfcf3f30f1
noncomputable def c5849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff33830f3c3fff2fff43f23fc8cce
noncomputable def c5849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5849tl c5849tr
noncomputable def c5849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5849t⟩
theorem c5849tl_closed : every (GhostNGram.checkLocal c5849M c5849S 1) c5849tl.values = true := by
  decide +kernel
theorem c5849tr_closed : every (GhostNGram.checkLocal c5849M c5849S 1) c5849tr.values = true := by
  decide +kernel
theorem c5849t_closed : every (GhostNGram.checkLocal c5849M c5849S 1) c5849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5849tl c5849tr (by decide +kernel) c5849tl_closed c5849tr_closed
noncomputable def c5849 : VerifiedNonhalting4 := ⟨c5849M,
  GhostNGram.check_neverHalts c5849M c5849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5849t_closed)⟩
noncomputable def c5850M : Machine 4 := unpackMachine4 3870663557
noncomputable def c5850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7c3d03f4cfdc3c7c3103c4cfc00c0c3cf3f0c3d
noncomputable def c5850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cccef33b30f3fc83f2cfc80f23ff7ffdc3cbff2
noncomputable def c5850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c5850tl c5850tr
noncomputable def c5850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5850t⟩
theorem c5850tl_closed : every (GhostNGram.checkLocal c5850M c5850S 1) c5850tl.values = true := by
  decide +kernel
theorem c5850tr_closed : every (GhostNGram.checkLocal c5850M c5850S 1) c5850tr.values = true := by
  decide +kernel
theorem c5850t_closed : every (GhostNGram.checkLocal c5850M c5850S 1) c5850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c5850tl c5850tr (by decide +kernel) c5850tl_closed c5850tr_closed
noncomputable def c5850 : VerifiedNonhalting4 := ⟨c5850M,
  GhostNGram.check_neverHalts c5850M c5850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5850t_closed)⟩
noncomputable def c5851M : Machine 4 := unpackMachine4 7710663557
noncomputable def c5851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4f3dffc40f1f3c4c3df0c4cfc3ff0c3c00c003cf0f3f31
noncomputable def c5851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0fff3bcce3f3830f0fc8ffdfff7cfd03f4cfd0ff4cce
noncomputable def c5851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c5851tl c5851tr
noncomputable def c5851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5851t⟩
theorem c5851tl_closed : every (GhostNGram.checkLocal c5851M c5851S 1) c5851tl.values = true := by
  decide +kernel
theorem c5851tr_closed : every (GhostNGram.checkLocal c5851M c5851S 1) c5851tr.values = true := by
  decide +kernel
theorem c5851t_closed : every (GhostNGram.checkLocal c5851M c5851S 1) c5851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c5851tl c5851tr (by decide +kernel) c5851tl_closed c5851tr_closed
noncomputable def c5851 : VerifiedNonhalting4 := ⟨c5851M,
  GhostNGram.check_neverHalts c5851M c5851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5851t_closed)⟩
noncomputable def c5852M : Machine 4 := unpackMachine4 14110663557
noncomputable def c5852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f4cfc00c0cf0f3c3c31
noncomputable def c5852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce3ff7ffd0fcbcce
noncomputable def c5852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5852tl c5852tr
noncomputable def c5852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5852t⟩
theorem c5852tl_closed : every (GhostNGram.checkLocal c5852M c5852S 1) c5852tl.values = true := by
  decide +kernel
theorem c5852tr_closed : every (GhostNGram.checkLocal c5852M c5852S 1) c5852tr.values = true := by
  decide +kernel
theorem c5852t_closed : every (GhostNGram.checkLocal c5852M c5852S 1) c5852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5852tl c5852tr (by decide +kernel) c5852tl_closed c5852tr_closed
noncomputable def c5852 : VerifiedNonhalting4 := ⟨c5852M,
  GhostNGram.check_neverHalts c5852M c5852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5852t_closed)⟩
noncomputable def c5853M : Machine 4 := unpackMachine4 16670663557
noncomputable def c5853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3c33f00f1
noncomputable def c5853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce33cbcf20fcbcce
noncomputable def c5853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5853tl c5853tr
noncomputable def c5853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5853t⟩
theorem c5853tl_closed : every (GhostNGram.checkLocal c5853M c5853S 1) c5853tl.values = true := by
  decide +kernel
theorem c5853tr_closed : every (GhostNGram.checkLocal c5853M c5853S 1) c5853tr.values = true := by
  decide +kernel
theorem c5853t_closed : every (GhostNGram.checkLocal c5853M c5853S 1) c5853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5853tl c5853tr (by decide +kernel) c5853tl_closed c5853tr_closed
noncomputable def c5853 : VerifiedNonhalting4 := ⟨c5853M,
  GhostNGram.check_neverHalts c5853M c5853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5853t_closed)⟩
noncomputable def c5854M : Machine 4 := unpackMachine4 20510663557
noncomputable def c5854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1f0f7cf1fcc40f10fc7cfc3ff00fc00c00f033f3c31
noncomputable def c5854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfffcef338fce0cffffd0fc83fd33f7cfd3ff4cce
noncomputable def c5854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c5854tl c5854tr
noncomputable def c5854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5854t⟩
theorem c5854tl_closed : every (GhostNGram.checkLocal c5854M c5854S 1) c5854tl.values = true := by
  decide +kernel
theorem c5854tr_closed : every (GhostNGram.checkLocal c5854M c5854S 1) c5854tr.values = true := by
  decide +kernel
theorem c5854t_closed : every (GhostNGram.checkLocal c5854M c5854S 1) c5854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c5854tl c5854tr (by decide +kernel) c5854tl_closed c5854tr_closed
noncomputable def c5854 : VerifiedNonhalting4 := ⟨c5854M,
  GhostNGram.check_neverHalts c5854M c5854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5854t_closed)⟩
noncomputable def c5855M : Machine 4 := unpackMachine4 21790663557
noncomputable def c5855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3d03f7c3dffc4c3d3cf7f3103c4ffc00c0cfcf0c7cf1
noncomputable def c5855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3f3bfce0cfc3f23338ffdf3f43fdfff7cce
noncomputable def c5855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5855tl c5855tr
noncomputable def c5855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5855t⟩
theorem c5855tl_closed : every (GhostNGram.checkLocal c5855M c5855S 1) c5855tl.values = true := by
  decide +kernel
theorem c5855tr_closed : every (GhostNGram.checkLocal c5855M c5855S 1) c5855tr.values = true := by
  decide +kernel
theorem c5855t_closed : every (GhostNGram.checkLocal c5855M c5855S 1) c5855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5855tl c5855tr (by decide +kernel) c5855tl_closed c5855tr_closed
noncomputable def c5855 : VerifiedNonhalting4 := ⟨c5855M,
  GhostNGram.check_neverHalts c5855M c5855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5855t_closed)⟩
noncomputable def c5856M : Machine 4 := unpackMachine4 3886663557
noncomputable def c5856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c3103c4cfc00c0c30f3f30f1
noncomputable def c5856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc0f3fcbff233fb0320fc8ffd0ff73fdfff73f2
noncomputable def c5856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5856tl c5856tr
noncomputable def c5856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5856t⟩
theorem c5856tl_closed : every (GhostNGram.checkLocal c5856M c5856S 1) c5856tl.values = true := by
  decide +kernel
theorem c5856tr_closed : every (GhostNGram.checkLocal c5856M c5856S 1) c5856tr.values = true := by
  decide +kernel
theorem c5856t_closed : every (GhostNGram.checkLocal c5856M c5856S 1) c5856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5856tl c5856tr (by decide +kernel) c5856tl_closed c5856tr_closed
noncomputable def c5856 : VerifiedNonhalting4 := ⟨c5856M,
  GhostNGram.check_neverHalts c5856M c5856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5856t_closed)⟩
noncomputable def c5857M : Machine 4 := unpackMachine4 16686663557
noncomputable def c5857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3f0fc83fdf0c8cfe33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c5857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5857t⟩
theorem c5857t_closed : every (GhostNGram.checkLocal c5857M c5857S 1) c5857t.values = true := by
  decide +kernel
noncomputable def c5857 : VerifiedNonhalting4 := ⟨c5857M,
  GhostNGram.check_neverHalts c5857M c5857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5857t_closed)⟩
noncomputable def c5858M : Machine 4 := unpackMachine4 2622663557
noncomputable def c5858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff70fdf0f40fd33f40f1c3c7cfc00c0cfcf0c4c3d
noncomputable def c5858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff3f83cfcf3cff2ffc83f23ff7ffdcfc8cfe
noncomputable def c5858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c5858tl c5858tr
noncomputable def c5858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5858t⟩
theorem c5858tl_closed : every (GhostNGram.checkLocal c5858M c5858S 1) c5858tl.values = true := by
  decide +kernel
theorem c5858tr_closed : every (GhostNGram.checkLocal c5858M c5858S 1) c5858tr.values = true := by
  decide +kernel
theorem c5858t_closed : every (GhostNGram.checkLocal c5858M c5858S 1) c5858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c5858tl c5858tr (by decide +kernel) c5858tl_closed c5858tr_closed
noncomputable def c5858 : VerifiedNonhalting4 := ⟨c5858M,
  GhostNGram.check_neverHalts c5858M c5858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5858t_closed)⟩
noncomputable def c5859M : Machine 4 := unpackMachine4 7742663557
noncomputable def c5859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3df3c7f3103c7ff13ff3f3c33f033c00c03303cf3c31
noncomputable def c5859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcffffbcfe3ff83cf0fc8ffdfff7cfd03f4cfd0ff4cfe
noncomputable def c5859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c5859tl c5859tr
noncomputable def c5859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5859t⟩
theorem c5859tl_closed : every (GhostNGram.checkLocal c5859M c5859S 1) c5859tl.values = true := by
  decide +kernel
theorem c5859tr_closed : every (GhostNGram.checkLocal c5859M c5859S 1) c5859tr.values = true := by
  decide +kernel
theorem c5859t_closed : every (GhostNGram.checkLocal c5859M c5859S 1) c5859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c5859tl c5859tr (by decide +kernel) c5859tl_closed c5859tr_closed
noncomputable def c5859 : VerifiedNonhalting4 := ⟨c5859M,
  GhostNGram.check_neverHalts c5859M c5859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5859t_closed)⟩
noncomputable def c5860M : Machine 4 := unpackMachine4 14142663557
noncomputable def c5860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c0cfcf3f00f1
noncomputable def c5860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe3ff7ffd0fcbcfe
noncomputable def c5860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5860tl c5860tr
noncomputable def c5860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5860t⟩
theorem c5860tl_closed : every (GhostNGram.checkLocal c5860M c5860S 1) c5860tl.values = true := by
  decide +kernel
theorem c5860tr_closed : every (GhostNGram.checkLocal c5860M c5860S 1) c5860tr.values = true := by
  decide +kernel
theorem c5860t_closed : every (GhostNGram.checkLocal c5860M c5860S 1) c5860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5860tl c5860tr (by decide +kernel) c5860tl_closed c5860tr_closed
noncomputable def c5860 : VerifiedNonhalting4 := ⟨c5860M,
  GhostNGram.check_neverHalts c5860M c5860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5860t_closed)⟩
noncomputable def c5861M : Machine 4 := unpackMachine4 15422663557
noncomputable def c5861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3f83f233f83fff3f7c3d33f7c3100c0cfc03c43fd
noncomputable def c5861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5861t⟩
theorem c5861t_closed : every (GhostNGram.checkLocal c5861M c5861S 1) c5861t.values = true := by
  decide +kernel
noncomputable def c5861 : VerifiedNonhalting4 := ⟨c5861M,
  GhostNGram.check_neverHalts c5861M c5861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5861t_closed)⟩
noncomputable def c5862M : Machine 4 := unpackMachine4 16702663557
noncomputable def c5862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe0fc8cfe0fffc3d33f7c3100c0cfc03c43fd
noncomputable def c5862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5862t⟩
theorem c5862t_closed : every (GhostNGram.checkLocal c5862M c5862S 1) c5862t.values = true := by
  decide +kernel
noncomputable def c5862 : VerifiedNonhalting4 := ⟨c5862M,
  GhostNGram.check_neverHalts c5862M c5862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5862t_closed)⟩
noncomputable def c5863M : Machine 4 := unpackMachine4 20542663557
noncomputable def c5863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c43f10ff0ffc00c03f033f3ffc
noncomputable def c5863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcfe0ffcffffff43f2f3f43fd3ff4cfe
noncomputable def c5863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5863tl c5863tr
noncomputable def c5863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5863t⟩
theorem c5863tl_closed : every (GhostNGram.checkLocal c5863M c5863S 1) c5863tl.values = true := by
  decide +kernel
theorem c5863tr_closed : every (GhostNGram.checkLocal c5863M c5863S 1) c5863tr.values = true := by
  decide +kernel
theorem c5863t_closed : every (GhostNGram.checkLocal c5863M c5863S 1) c5863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5863tl c5863tr (by decide +kernel) c5863tl_closed c5863tr_closed
noncomputable def c5863 : VerifiedNonhalting4 := ⟨c5863M,
  GhostNGram.check_neverHalts c5863M c5863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5863t_closed)⟩
noncomputable def c5864M : Machine 4 := unpackMachine4 21822663557
noncomputable def c5864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c0cfc3ff00f1
noncomputable def c5864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe3ff7ffd0fcbcfe
noncomputable def c5864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5864tl c5864tr
noncomputable def c5864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5864t⟩
theorem c5864tl_closed : every (GhostNGram.checkLocal c5864M c5864S 1) c5864tl.values = true := by
  decide +kernel
theorem c5864tr_closed : every (GhostNGram.checkLocal c5864M c5864S 1) c5864tr.values = true := by
  decide +kernel
theorem c5864t_closed : every (GhostNGram.checkLocal c5864M c5864S 1) c5864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5864tl c5864tr (by decide +kernel) c5864tl_closed c5864tr_closed
noncomputable def c5864 : VerifiedNonhalting4 := ⟨c5864M,
  GhostNGram.check_neverHalts c5864M c5864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5864t_closed)⟩
noncomputable def c5865M : Machine 4 := unpackMachine4 1294671557
noncomputable def c5865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccef338ff20fcb3f2ffc8ffd0ff73fd03c403033f3cfcc3c7ffd
noncomputable def c5865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5865t⟩
theorem c5865t_closed : every (GhostNGram.checkLocal c5865M c5865S 1) c5865t.values = true := by
  decide +kernel
noncomputable def c5865 : VerifiedNonhalting4 := ⟨c5865M,
  GhostNGram.check_neverHalts c5865M c5865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5865t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
