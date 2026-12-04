import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c1026M : Machine 4 := unpackMachine4 723867477
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22bb0003d25b456064e8662b30003d250000000c8062b3000c9e88aec00327a0d158193a19b66d3a3b3100034e8ecc4366d3a3b311764800018000000000601664800018001a20001633368800c5cc
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d9b01938d3000c000e24cd9b01938d38acc000120c06cb274b3acdb2c9d2cea2bb0000483cda2c9d1cb976d000060e01a2c9d1cb80000064302b456064e964d15800030259b4000183ad158000b32
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 899126213209) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x3274032600300018000), (unpackWindows 12 3 5 0xcdb20366d9b1b368aed9b44068da2b345715980030000), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 899126213209) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 727067477
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b0c103370cd000700100c0c3030f00c1
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f33c0bf02f008302cc0800e
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 730267477
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd00080c100c0c3030f30c1
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cff020c0b3023c0800e
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 733467477
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080cdc3340c100c0c3030f30c1
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00ecc08f02fc08033
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 739867477
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0200fbc0203370cd030403030c0c3cc304302
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 743067477
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3040cdc334c0100c0c3030f00c1
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03ecc08f02fc0b03e
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 746267477
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080cdc3340c100c0c3030f30c1
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c0803e
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 749467477
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30f00c100c0c30f0c30c1
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf03330cc0f3fc0803e0c0b3023c0b03e
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 755867477
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00cc00f3c00f8f00200c083f3e3cf040cfc00307c0f0000c330300c0f3c0cd
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0x3c3f00), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 759067477
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0200fbc0203370cd030403030c0c3cc304302
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 765467477
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0200fbc0203370cd030403030c0c3cc304302
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 1984675477
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0f3c3cff02cc08f02c0cfc0203370cd030403030c0c3cc304302
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 3264675477
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080cdc33400200040c100c0c3030f30c1
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cc0f3c3cff020c0b3023c08033
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 4544675477
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203370cd00080c100c0c3030f30c1
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f3c3cc033cc08f02fc0b033
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 5824675477
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080cdc3340c100c0c3030f30c1
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f3c3cc033cc08f02fc0b033
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 9664675477
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b0c103370cd000700100c0c3030f00c1
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f03303cf0f33c0bf02f008302cc08033
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 10944675477
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd00080c100c0c3030f30c1
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cc0f3c3cff020c0b3023c08033
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 12224675477
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080cdc3340c100c0c3030f30c1
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f3c3cc033cc08f02fc0b033
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 14784675477
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3c3cff02cc08f02c0cfc0203370cd030403030c0c3cc304302
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 17344675477
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080cdc3340c100c0c3030f30c1
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3c3cff020c0b3023c0b033
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 18624675477
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30f00c100c0c30f0c30c1
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0f3c3cc03ffc0b0330c0b3023c08c33
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 22464675477
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3c3cff02cc08f02c0cfc0203370cd030403030c0c3cc304302
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 23744675477
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203370cdf0080c100c0c3030f30c1
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3c3cf0c23c0bf02030b033
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 25024675477
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3c3cff02cc08f02c0cfc0203370cd030403030c0c3cc304302
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 3264691477
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a23d5dcb69c88f5772dcd39abbb31000000032018acc000f494d15807ab98e45601eae60068800058c000000006016648000180a72200016300036aeecc4
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x366801e997f99a007a65f8acc000120c0030003893cd38000e32f99a0072e3201b23d5e8e8000006430234560000c0b9158000302366801cb8ca9cc8f57a3a
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3523483810153) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf43d5c0018000), (unpackWindows 12 3 5 0xcd394e6406cf33436694e44068f22b345715980030000), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3523483810153) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 4544691477
noncomputable def c1051tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x366daabb312d9b6aaecc48aedaabb313326007aa98000daabb3124cb6aaecc45c9801eaa60d15807aa98b45601eaa61864800018000000000601664800018001a20001631926007aa98
noncomputable def c1051tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb6643d578c4d15800030293243d578c73688f5572d8ae43d578c4d990f55e315da23d55cb64c30003d2501a23d55cb4000000320165a201e9753368807a5d48acc000f4959688f5572d
noncomputable def c1051tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1608599971284) c1051tll c1051tlr
noncomputable def c1051trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5db3aaf2d2996ceabcb4acc99aaf2d297266abcb4a6499aaf2d2806ceabcb4a3457aaf2d2996c8f5593acdb23d564e806c8f5593a64980000c0800000643025db23d564ead15eabcb4a
noncomputable def c1051trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd9b0f558f3b66c3d563ce2bb0f558f3366401e995ed99007a657932c3d563ce2b9000060f9324000183e2b30000483b456000e5ab326000396a930c000120c0030003893
noncomputable def c1051tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3533930482506) c1051trl c1051trr
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590748513026) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf43d540018000), (unpackWindows 25 3 5 0x66d965b2bb6406cdb36366d265a2bb5b323665264a2b966d165a2bb44068e64c6498b932d159a2b930d15980030000), c1051t⟩
theorem c1051tll_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tll.values = true := by
  decide +kernel
theorem c1051tlr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tlr.values = true := by
  decide +kernel
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1608599971284) c1051tll c1051tlr (by decide +kernel) c1051tll_closed c1051tlr_closed
theorem c1051trl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trl.values = true := by
  decide +kernel
theorem c1051trr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trr.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3533930482506) c1051trl c1051trr (by decide +kernel) c1051trl_closed c1051trr_closed
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590748513026) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 5824691477
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaacc000f4940688f5772dcc99abbb35000000032018acc000f494d15807ab98655601eae60068800058c000000006016648000180932a00016300036aeecc4
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1999007a65fcc98000ebaeab30000483000c000e24cd99007a65f01b23d5e4ea4cc8f5793a34560000c09955800030200000190c0a2b30000483
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2528275429165) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf43d5c0018000), (unpackWindows 13 3 5 0x499901b326559991b3201a399319559a2baacd15980030000), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2528275429165) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 8384691477
noncomputable def c1053tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6bb18cac8000ccabaf1000362aebc43456c632b2000032aea9800000000601664800018001a20001630d158078a98
noncomputable def c1053tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3319575d8acc000f094068b19572d01a23c55cb4000000320101af8632b2006b8f0cac801a2cab975000055d5201
noncomputable def c1053tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 899226847944) c1053tll c1053tlr
noncomputable def c1053trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22b30000483345786564e806be19593a01ae3c564e8d15b19593a34560000c0800000643020000ea90c0806bb19593a
noncomputable def c1053trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x35e401e195e2b90f0c65735e43c3195e2b9618c657000d575624e2b9318c65735e4c63195cd79618c657
noncomputable def c1053tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320851) c1053trl c1053trr
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 907630429) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1e078ad5d5c32ac6559570f0cc318c6300018000), (unpackWindows 6 3 5 0x6b80d1345715980030000), c1053t⟩
theorem c1053tll_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tll.values = true := by
  decide +kernel
theorem c1053tlr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tlr.values = true := by
  decide +kernel
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 899226847944) c1053tll c1053tlr (by decide +kernel) c1053tll_closed c1053tlr_closed
theorem c1053trl_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053trl.values = true := by
  decide +kernel
theorem c1053trr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053trr.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320851) c1053trl c1053trr (by decide +kernel) c1053trl_closed c1053trr_closed
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 907630429) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 10944691477
noncomputable def c1054tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xde3e000e7c178f80739f001b739f2f8006d8e7cbe0345739f2f8178f80039f001a3cbb9770d15807cb98000dcbbb710068800058c0000000060166480001800001cbbae60d158e7cbe0
noncomputable def c1054tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdbc0073e7d8af039cf9f40034f9776d01a23e5dcb4068cf9772d8af001cf9f400000032010001775c80578fce739f05e3e39ce7c378f8e739f0de3f39ce7c22b30003e25
noncomputable def c1054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3818092182000) c1054tll c1054tlr
noncomputable def c1054trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1b73e3314a2b3000048301b63e3314806dcf97a3a34563e33148d15cf8cc5201b63e5e8e80003ae430234563e5e8e8d1580003028af139cf9f4dbc4e73e7d00000190c08d15cf97a3a
noncomputable def c1054trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22ba4e7c65f36e939f197e2ba0e7c65f8ae801f197cdba007c65f36e839f197cdbc0e7cfb38af139f3eccdbc007cfb3000d775e24e2bc007cfb38af039f3eccdbc4e7cfb3
noncomputable def c1054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320851) c1054trl c1054trr
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 943834218109) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cf839f003e4f971f2f775e7398e7300e7cbb80018000), (unpackWindows 8 3 5 0x1b66de22bc00d1345715980030000), c1054t⟩
theorem c1054tll_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tll.values = true := by
  decide +kernel
theorem c1054tlr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tlr.values = true := by
  decide +kernel
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3818092182000) c1054tll c1054tlr (by decide +kernel) c1054tll_closed c1054tlr_closed
theorem c1054trl_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054trl.values = true := by
  decide +kernel
theorem c1054trr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054trr.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320851) c1054trl c1054trr (by decide +kernel) c1054trl_closed c1054trr_closed
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 943834218109) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 12224691477
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0083ccd3f33430cd00307c0cd3c334033cfccc0303cfc0c00030cc0c0f0303ccc0333c
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c30ff003cc30f033ccfc33003ccc00f3c0cfc0330c0cc3cc20c308f0c23f3083c33
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3f00), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 14784691477
noncomputable def c1056tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1b339f2f4000372eecc401b239f2f40d15ce7cbd00001cbbae60d15807ab9800000000601664800018001a200016300036aeecc4
noncomputable def c1056tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8acc000f497346ce739f00000000c8040005dd72015d1a39ce7c33468e739f0cd1a000e7a174680739f0cd1a01ce7c1746ce739f0
noncomputable def c1056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28172019164) c1056tll c1056tlr
noncomputable def c1056trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb90c080034f9776534560000c080000064302366839cf8d62ba4e73e3501a33e5dcb4d9a0073e358ae839cf8d4d9a4e73e35
noncomputable def c1056trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x366939f1b7e2ba0e7c6df366839f1b7e2ba4e7c6df000c000e24c0035dd789334573e5e8e806ccf97a3a8acc000120cd9a007a6df
noncomputable def c1056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29141334586) c1056trl c1056trr
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28067591981) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cf839f003d4f971eaf775e7398e7300e7cbb80018000), (unpackWindows 8 3 5 0x1b26cd22ba00d1345715980030000), c1056t⟩
theorem c1056tll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tll.values = true := by
  decide +kernel
theorem c1056tlr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlr.values = true := by
  decide +kernel
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28172019164) c1056tll c1056tlr (by decide +kernel) c1056tll_closed c1056tlr_closed
theorem c1056trl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trl.values = true := by
  decide +kernel
theorem c1056trr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trr.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29141334586) c1056trl c1056trr (by decide +kernel) c1056trl_closed c1056trr_closed
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28067591981) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 17344691477
noncomputable def c1057tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33c3ccc0303c00cf03330000c3303000cc33330
noncomputable def c1057tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33340ccd33334c0cd0ccf000c103307c0cd
noncomputable def c1057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c1057tll c1057tlr
noncomputable def c1057trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc2cc308f0c20f3080302cf33730023c00830c2
noncomputable def c1057trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cffc03f30cfc0cf3300cfc033003ccc03f
noncomputable def c1057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64706) c1057trl c1057trr
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c1057t⟩
theorem c1057tll_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tll.values = true := by
  decide +kernel
theorem c1057tlr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tlr.values = true := by
  decide +kernel
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c1057tll c1057tlr (by decide +kernel) c1057tll_closed c1057tlr_closed
theorem c1057trl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057trl.values = true := by
  decide +kernel
theorem c1057trr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057trr.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64706) c1057trl c1057trr (by decide +kernel) c1057trl_closed c1057trr_closed
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 18624691477
noncomputable def c1058tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c33cfccc0303c3c0f03330cccc0f030000c3303000cc0f330
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334cccdf033430cdcc33400c103304f33c0ccf3333cfccf0c0cd
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c1058tll c1058tlr
noncomputable def c1058trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3083cc20c30b30c23c308f002fc008fccd0f3373ccdff3340302
noncomputable def c1058trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cffc33fcf3ccc03ff00fc00f3cc3cfc0333f30bfcc2cc0cc0cf3
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1058t⟩
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tll.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlr.values = true := by
  decide +kernel
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trl.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trr.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 21184691477
noncomputable def c1059tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff00c0f0f3f03f3c033f00ffc030f03c3c0f330000c3303003cc03cf0
noncomputable def c1059tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff34f00200f3433cd03f340cc1f03343f3c0ccf00f3c003043ccd
noncomputable def c1059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c1059tll c1059tlr
noncomputable def c1059trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ccc03f3ff0bc033003cc33c23cf083cc20c308f0c23f3083fc2
noncomputable def c1059trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fffcffff33fcc3fff0ffcc0fff03fccf3f30cffc33ff3cfcccff
noncomputable def c1059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c1059trl c1059trr
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3f00), c1059t⟩
theorem c1059tll_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tll.values = true := by
  decide +kernel
theorem c1059tlr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tlr.values = true := by
  decide +kernel
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c1059tll c1059tlr (by decide +kernel) c1059tll_closed c1059tlr_closed
theorem c1059trl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059trl.values = true := by
  decide +kernel
theorem c1059trr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059trr.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c1059trl c1059trr (by decide +kernel) c1059trl_closed c1059trr_closed
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 23744691477
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00200c0800c1f03343ccd0c0f0033c000c330303ccc0333c
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cfcc03ff00fcc33ff00cc00f33c3083cc23f3080cf3
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3f00), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 25024691477
noncomputable def c1061tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3c0f3f03c00cf3f330000c330303ccc0303c
noncomputable def c1061tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x302ff334f002fc0083ccdfccf000c1f0334fccd
noncomputable def c1061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c1061tll c1061tlr
noncomputable def c1061trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3f00cc00f30c3ccfcc23c30bf0c20f30bfcc2
noncomputable def c1061trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cffc03f30cfffcf3033cc3cf33f3ccc03f
noncomputable def c1061tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c1061trl c1061trr
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c1061t⟩
theorem c1061tll_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tll.values = true := by
  decide +kernel
theorem c1061tlr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tlr.values = true := by
  decide +kernel
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c1061tll c1061tlr (by decide +kernel) c1061tll_closed c1061tlr_closed
theorem c1061trl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061trl.values = true := by
  decide +kernel
theorem c1061trr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061trr.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c1061trl c1061trr (by decide +kernel) c1061trl_closed c1061trr_closed
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 711099477
noncomputable def c1062tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cccfc03ff0cffc330f0000c330300c3c033f0
noncomputable def c1062tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd0fc04ff01003040f0130c0433013cc04cf01
noncomputable def c1062tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c1062tll c1062tlr
noncomputable def c1062trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c02f3f34f002030080fcd00f34c3cdf0f34cfcd
noncomputable def c1062trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0f3333ccc0333030383c0ef00ccc333
noncomputable def c1062tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1062trl c1062trr
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0xf0fc300), c1062t⟩
theorem c1062tll_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tll.values = true := by
  decide +kernel
theorem c1062tlr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tlr.values = true := by
  decide +kernel
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c1062tll c1062tlr (by decide +kernel) c1062tll_closed c1062tlr_closed
theorem c1062trl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062trl.values = true := by
  decide +kernel
theorem c1062trr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062trr.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1062trl c1062trr (by decide +kernel) c1062trl_closed c1062trr_closed
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 714299477
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00b00c130337c0cd0cc04f301000c330300c0f000c1
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f30f03bc033003cc0c0ec0c08c302f0c0b0c0e
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3c3f0cc00), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 717499477
noncomputable def c1064tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc333f00ffc330f0000c330300c3c033f0
noncomputable def c1064tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033400c1303343f010cc04f30103c04ff01
noncomputable def c1064tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c1064tll c1064tlr
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc0f3333ccc03330f03bc03330ccc03023c0080c0233f34c3cdf0f340fcdf3f340c0e
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0xf0fc300), c1064t⟩
theorem c1064tll_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tll.values = true := by
  decide +kernel
theorem c1064tlr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tlr.values = true := by
  decide +kernel
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c1064tll c1064tlr (by decide +kernel) c1064tll_closed c1064tlr_closed
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 723899477
noncomputable def c1065tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x336780718e85d9e38c63a176780038e8cd9e000e3a176780718e80001aa326600036a8ccbc000000006016648000180019e0001630067ea8c5cc
noncomputable def c1065tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd9b0e31d3d7aed18c74f5ebb0071d3d366c01c74f5ebb0e31d3d0001464c804cf5807aa195d9f18c63a3367c6318e80000000c805eb30003d25
noncomputable def c1065tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3532491266280) c1065tll c1065tlr
noncomputable def c1065trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcf58f54b3201b23d52cc80003264302019e3d518b8067c75462e01b318ea964cf5800030233d638ea96406c8e3aa5933d718ea9640000064302
noncomputable def c1065trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ebb463a7d3366d18e9f4cd9b007a7d37aec38e9f4cd9b0e3a7d3000c000de4c003519379301b31d52cc800347546667acc000120debb007a7d3
noncomputable def c1065tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890609421106) c1065trl c1065trr
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 935034297661) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8c7438e803d47541ea9464e3188e3100e3aa300018000), (unpackWindows 8 3 5 0x1b26cd9ebb00cf33d6f5980030000), c1065t⟩
theorem c1065tll_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tll.values = true := by
  decide +kernel
theorem c1065tlr_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tlr.values = true := by
  decide +kernel
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3532491266280) c1065tll c1065tlr (by decide +kernel) c1065tll_closed c1065tlr_closed
theorem c1065trl_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065trl.values = true := by
  decide +kernel
theorem c1065trr_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065trr.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890609421106) c1065trl c1065trr (by decide +kernel) c1065trl_closed c1065trr_closed
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 935034297661) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 727099477
noncomputable def c1066tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x46349197acc000e89400049949190000000c804cf580749190000c8d2464067c9918d0019ec8c6340067800058c000000006016648000180019f4932340067c6318d0
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x332347cb000d18d1f2c0030003793019e3a498b9eb30000483000d2651f2c00000643020000ca48c080034631a3d000d26468f40033231a3d33d60000c080004692302
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 891603517) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118d191a499400e83a4a318b231932349300018000), (unpackWindows 5 3 5 0xcf33d6f5980030000), c1066t⟩
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 891603517) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 730299477
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35e31d3d7acc000f4940034631d3d000118ea464000000320133d601ea4640005e3a919019f2bc63a0067c6318e8019f78c63a0067800058c00000000601664800018005323d4aec0067ea578e8
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa6a4ccf3000d78e9f2c0034afa7cb000c000de4c0036a4ce3e7acc000120c003463a7cb00012672868000475230200017d48c08cf5800030200012bea54400a6a57d6500000190c080678f5262e
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 883891517) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x95f578ea31d007ad4ae3d4a578de318c63a9300018000), (unpackWindows 6 3 5 0xa00cf33d6f5980030000), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 883891517) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 739899477
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfb628662b30003c25000139e28640000003201345601e28640005a78a1901a2fb4e780068ce739e001a369ce780068800058c000000006016648000180345a01e1f40068e1f69e0
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd69e234c0033ed88d3000c000e24c0688f146ae8acc000120c0034e788d300013c50c08d15800030200000190c080033ed3c45000d39cf1140035a73c45000d87db1140005b14302
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28067298101) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xfb62d3c4e7800f187d9f69da739ce63c3c0018000), (unpackWindows 5 3 5 0xd1345715980030000), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28067298101) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 743099477
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c033003ccf00200c083c3e3cc0400c1000c330300c0f3c0cd
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 746299477
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f3f00cc00f30f0f803023cc0b3c3ef0334f30100304303c000c33030cc0f0f002
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 749499477
noncomputable def c1071tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19f48c63600678e318d8019f18c6361ed780038d8000000006016648000180019e000163006780718d8
noncomputable def c1071tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19e38da8d40005a969197acc000ec940004636919019f1b52360000000320133d601da4640005236919
noncomputable def c1071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27878037720) c1071tll c1071tlr
noncomputable def c1071trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11b48c08cf5800030200000190c080035a91b3d000c38c6cf40034631b3d000d48c6cf400346d4b3d
noncomputable def c1071trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6a59f2c00346367cb000d48d9f2ccf680767cb019e3b49ab9eb30000483000c000de4c0030e367cb
noncomputable def c1071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86844162) c1071trl c1071trr
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890803526461) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5a96a46d18d871b00768da96a46918c6311c6201c40018000), (unpackWindows 6 3 5 0x6799ed33d6f5980030000), c1071t⟩
theorem c1071tll_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tll.values = true := by
  decide +kernel
theorem c1071tlr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tlr.values = true := by
  decide +kernel
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27878037720) c1071tll c1071tlr (by decide +kernel) c1071tll_closed c1071tlr_closed
theorem c1071trl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trl.values = true := by
  decide +kernel
theorem c1071trr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trr.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86844162) c1071trl c1071trr (by decide +kernel) c1071trl_closed c1071trr_closed
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890803526461) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 755899477
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc000e24c0668f12ad68acc000120c0688f127ae34560000c08000006430201ae3c4aaf8d158078919000d8955b700000003201000d8955ad0000000018059920000600068800058c000d893ef122b30003c25
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c480018000), (unpackWindows 5 3 5 0xd1345715980030000), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 759099477
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x46349197acc000e89400049b49190000000c804cf580749190000d8d2464067c9b18d0019ed8c6340067800058c000000006016648000180019f4936340067c6318d0
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x336347cb000d18d1f2c0030003793019e3a49ab9eb30000483000d26d1f2c00000643020000da48c080034631a3d000d26c68f40033631a3d33d60000c080004692302
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 891607613) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118d1b1a49b400e83a4a318b631936349340018000), (unpackWindows 5 3 5 0xcf33d6f5980030000), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 891607613) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 704707477
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f33c08302cc0bf02c3370c10334c3c00c0c300307c02
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 9664715477
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc8c68940004631a25001318c634000000032017acc000e894009c68c8d000134646340067800058c0000000060166480001807ae6000e340004b2318d0
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x519499b019e38d18bc0004634483000c000de4ccf5807499b00000190c09eb3000048333d601c69340005191a4d33d60000c080003234483
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 879282749) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1c6918c5918d19100e31a300018000), (unpackWindows 5 3 5 0xcf33d6f5980030000), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 879282749) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 12224715477
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4631a25000198c6894000000320100134666340009c68ccd87acc000e894004c6318d0001398c6340067800058c0000000060166480001807ae6000e340004b3318d0
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x678e3462f000d1a32cfccf5807499b0000ccd120c00300037930001465a66deb30000483000118d120ccf5800030233d601c69340005199a4d00000190c080006634483
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53680677) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x51991c68ccc7318c63100e31a300018000), (unpackWindows 5 3 5 0xcf33d6f5980030000), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53680677) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 14784715477
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0334fff00c0f000c10cfc0f3f0000c33030fc3c03ff0
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc0f33003cc0f3f00c0bc03303f343fcd3c008f333
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 22464715477
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd8c68940004631a25001318c634000000032017acc000e894009c68d8d0001346c6340067800058c0000000060166480001807ae6000e340004b6318d0
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x51b499b019e38d1abc0004634483000c000de4ccf5807499b00000190c09eb3000048333d601c693400051b1a4d33d60000c080003634483
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 879286845) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1c6918c5b18d1b100e31a340018000), (unpackWindows 5 3 5 0xcf33d6f5980030000), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 879286845) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 704731477
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f33c08302cc0bf02c3f70c103f4c3c00c0c300307c02
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 707939477
noncomputable def c1080tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc33f33f0c0f0c3c03c30f000c303030c03f0
noncomputable def c1080tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc130f43c1cf04fc1c304cc13ff3c010307cc1
noncomputable def c1080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1080tll c1080tlr
noncomputable def c1080trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3bf02303bc0e0c0b302c3f4c02f008f02
noncomputable def c1080trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33f3bfcefc38ccef33b033
noncomputable def c1080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1080trl c1080trr
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1080t⟩
theorem c1080tll_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tll.values = true := by
  decide +kernel
theorem c1080tlr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tlr.values = true := by
  decide +kernel
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1080tll c1080tlr (by decide +kernel) c1080tll_closed c1080tlr_closed
theorem c1080trl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080trl.values = true := by
  decide +kernel
theorem c1080trr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080trr.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1080trl c1080trr (by decide +kernel) c1080trl_closed c1080trr_closed
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 711139477
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c130f40fdc007c0100c0c3030f00c1
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfc0ec0cc0f33c0bf02f008302cc08c0e
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 714339477
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008c3d03f70fdf0040c100c0c3030f30c1
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3fc08c0e0c0b3023c0bc0e
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 717539477
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304c3d03f7c0100c0c3030f00c1
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f03b03303cff020c0b3023c08c0e
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 723939477
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f7c0103070c1c0f0c3c00c0c3000f3c3c
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc0ef03b033cc08f02300bc020c0bf02
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 727139477
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdf0f40fdc0f70c100f4c3df0070013004c3c00c0c3000040c1
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f3f03b00e3038033fc0b3023c0bc02c008c020c0800e
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 730339477
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc008c0203f70fd00080c1c304c3c00c0c30f004c3d
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3f038033c0cc00ec038f020c0b302fc08c0e
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 739939477
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70c130f7c3d30f3c0100c0c30f0c00c1
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc3ef0fb033cc08f02f3f7c020c0bf02
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 743139477
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304c3d03f7c0100c0c3030f00c1
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f0fb03303cff020c0b3023c08c3e
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 746339477
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304c3d03f7c0100c0c3030f00c1
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f0fb03303cff020c0b3023c08c3e
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 749539477
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c010307c3000c0c3030f30c1
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cfc3ec0cfc333c0bf02f008302cc08c3e
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 755939477
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c130f7cfcf0040c103f30fc00c0c3030f0cfc
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc3ef0fb033cc08f02c3f7c020c0bf02
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 759139477
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f4c3df0f40fdf0040c100c0c3030f30c1
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfc3ec0cc0f33c0bf02f008302cc08c3e
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
