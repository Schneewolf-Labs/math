import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c1457M : Machine 4 := unpackMachine4 228636477
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0200f80fe03c40fd00c0c303033002
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 420636477
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f3c200f8f02300b302c3080fd3c300f13cc003030c03303033002
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 484636477
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e0f0f00203f43fd3008c0c0cc4cf000c0c303fc00f1
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 548636477
noncomputable def c1460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80f103f4c0c00c0c303cc0f0c
noncomputable def c1460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3c200f8f023008302cc0b0c2
noncomputable def c1460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1460tl c1460tr
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460tl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tl.values = true := by
  decide +kernel
theorem c1460tr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tr.values = true := by
  decide +kernel
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1460tl c1460tr (by decide +kernel) c1460tl_closed c1460tr_closed
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 612636477
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080f103f4c0c00c0c303cc0f0c
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0f3c2cc08f02c30803e
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 740636477
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f7f0cc003c400fd0c03030cc000c03030cc0c0f0cc
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f300fcc33f33cfccc03e300083002000fbc03e
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 1060636477
noncomputable def c1463tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aba035e9b158e80d7a6c563a005e9b318e8003a6c2aba005e9b318e8017a6c0026001aee0002df6950ced1a0002e600005f6918000000000603b468000180000a000143158e8003a6c
noncomputable def c1463tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x31da0003db55768005f6d40006d23281c6317dc71d000000032815768000f6d40555f71c742ab17dc71d158c0f71c7401543dc71d0aac0f71c74c6303dc71d158c5f71c74
noncomputable def c1463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3405507295852) c1463tll c1463tlr
noncomputable def c1463trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158c02fbec6c6300befb1b18c007bec62ab001efb1958c007bec62ab00befb1805502fbea601546befa9b1da000068e0000035f73405500003020000033a658002800672a
noncomputable def c1463trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158e82fb8d3c63a0bee34f18e807b8d32aba01ee34d58e807b8d32aba0bee34d5da00066dec7680019b795da00006de56306befb1b18c1afbec6c7680001b780001afb483
noncomputable def c1463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733393960646) c1463trl c1463trr
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3425773387189) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1afb05f601ec06b8017bed200180018000), (unpackWindows 11 3 5 0x18c7558e955dc630ac60aac63b4576802a80028000), c1463t⟩
theorem c1463tll_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tll.values = true := by
  decide +kernel
theorem c1463tlr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tlr.values = true := by
  decide +kernel
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3405507295852) c1463tll c1463tlr (by decide +kernel) c1463tll_closed c1463tlr_closed
theorem c1463trl_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463trl.values = true := by
  decide +kernel
theorem c1463trr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463trr.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733393960646) c1463trl c1463trr (by decide +kernel) c1463trl_closed c1463trr_closed
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3425773387189) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 1124636477
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffd003f4c0fd003c43fcccff300ff10cf33300ccc3333030000c030300c03333cc
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff3ccfcc03f30cfcc0ff330ff8c03e303fb3002300083002000f8cffe
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 1188636477
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203c40fd0008c0c00c0c303cc0f0c
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3c200fb0c20c0b3023c083c2
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 1252636477
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c008c0200f80f100c0c3030300fd
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 23079716477
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f133c7cf1f030c3100c3c303033c31
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3ec0ffc3e0cf8f3ef30803e300bc023308c3e
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 1319756477
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c4c0c00c3c3003c0ccc
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f03e0c3cc02cfc4ccdc00803e
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 2599756477
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f002300803e30c40f100c3c303030ccd
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 3879756477
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd30c4f3103c7ff03033f3000c3c30f3c0f0c
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0c3f0c20f0b3c2cc08f02c008c020c080c2
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 7719756477
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc30b3c200fb3023f370023008f02
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 10279756477
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0c2cf0803e300b3023f34002c008f02
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 15399756477
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f133c7cf1f030c3100c3c303033c31
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0f833f3cfc03ec008c02f008c3e
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 16679756477
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33700233c7cf13334c31f0c4c0c00c3c30f0300f1
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3cfbf3e0cfcc3ef0fbcc2f008cc200f833e
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 20519756477
noncomputable def c1475tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2d3666db11b8800044cb6e200011300544d99b6c000b36650300fa8000998000000006000004d99180000a00010336fa8000998
noncomputable def c1475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d6d80138b1b6de001aaa4a8d80138b145b6004e2c40078006aa9b5ad3666db000000032810000cc8ca051b78006aa9
noncomputable def c1475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1197035068268) c1475tll c1475tlr
noncomputable def c1475trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8d80ca7c6000a00194891b88006522b6e2001948b714000030246de004d956db7801365501500000c0800000ca796
noncomputable def c1475trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d6d826ccbf000009b32fca8d826ccbf45b609b32fd16b026cde6b5b60329f18054026cde62a2c09b379ad6b026cde6
noncomputable def c1475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1197625616326) c1475trl c1475trr
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013345365) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4d99002609b00030000), (unpackWindows 14 3 5 0x2d6da2db2a376b5916b1516b6e28dc6db7a36f001e02a00028000), c1475t⟩
theorem c1475tll_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tll.values = true := by
  decide +kernel
theorem c1475tlr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tlr.values = true := by
  decide +kernel
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1197035068268) c1475tll c1475tlr (by decide +kernel) c1475tll_closed c1475tlr_closed
theorem c1475trl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475trl.values = true := by
  decide +kernel
theorem c1475trr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475trr.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1197625616326) c1475trl c1475trr (by decide +kernel) c1475trl_closed c1475trr_closed
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013345365) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 21799756477
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc30b3c200fb3023f370023008f02
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 23079756477
noncomputable def c1477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13334f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c1477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0cfc0c2c30b3c20c0b302000b0023008f02
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tl.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tr.values = true := by
  decide +kernel
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 1319836477
noncomputable def c1478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0f3ccfdc008c020330c3100c3c3030300f1
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1478t⟩
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  decide +kernel
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 3879836477
noncomputable def c1479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03ec008c0203f80f130f4c0c00c3c3030c4cfd
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1479t⟩
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  decide +kernel
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 7719836477
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c0c3c30c31fcc3cf000c3c300cc3ff0
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0c2cf0803e300b30233f4ffdc008f02
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 10279836477
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133f4f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0c2cf0803e0c0b302000b0023008f02
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 14119836477
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff00fb002300b03ec3c4c3103c4c0c00c3c303330cfd
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 15399836477
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff002300803e30c40f100c3c303030cfd
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 16679836477
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002300bc3d33f7cfd30c7c3100c3c3030300f1
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff33fbcfe00f8c3ef0f8cff
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 21799836477
noncomputable def c1485tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30310cf30f3ccfcf30f0cc000c0f0300c033f0cc
noncomputable def c1485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc40ff10ffc4f3f1003c433f1ccfc7f3f1
noncomputable def c1485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c1485tll c1485tlr
noncomputable def c1485trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf83002cc00b30fdfffc7303d0c3f4c002
noncomputable def c1485trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ffc03ff30ffcc0fff00f8c0fef03fbc0ff
noncomputable def c1485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1485trl c1485trr
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1485t⟩
theorem c1485tll_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tll.values = true := by
  decide +kernel
theorem c1485tlr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tlr.values = true := by
  decide +kernel
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c1485tll c1485tlr (by decide +kernel) c1485tll_closed c1485tlr_closed
theorem c1485trl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trl.values = true := by
  decide +kernel
theorem c1485trr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trr.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1485trl c1485trr (by decide +kernel) c1485trl_closed c1485trr_closed
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 23079836477
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133f4f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0fff0c20f0b3c20c0b302000b0023008f02
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 174132477
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3334ccf130334c0f1300c400f1033c4330c0c033300c0ccc00030cc0c00330cccc3330c
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33303cc00c3303330f8c03e030f830033330b33023030b30023000830020cc08003e
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 174148477
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc008c0f130334c002cc030c031000c330300c03000f1
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0c3003cc00c3303300f80c3e0cc0b3302000f8cc3e
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 174156477
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0f03e300803e300f0cdc3c40cdc0c403030c0c0c03c7002
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 174220477
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f13333ccc00c0c303033031
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f03e30fbc3e300bc0203f70fdc00803e
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 174228477
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30030cf0c003e0c00833c203cf800f1303f4300c000c33030300c4c002
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 174236477
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f03e300803e300f0fdc3c40fdc0c403030c0c0c03c7002
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 494132477
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cc0200f800d00c0c0c03c7002
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 494156477
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c40f10034c0c00c0c303cc0f0c
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03000cc030c0f0c2300b3023c0803e
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 494220477
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cc0200f803d00c0c0c03c7002
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 494228477
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c03e300c0c2cc08f02c308c02000b00203c40303030f0c00f4302
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 494236477
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c300fb0023008c0300f433103c4ff000c0cf030303fd
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 8302084477
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e300f00200c0c0c03c4c02
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 22382084477
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e300f00200c0c0c03c4c02
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 750132477
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f340023c300f13337ff03033f3000c3c30f3c030c
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333ccc3c2cf0803e3c080c23008302cc0b0c2
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 750148477
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bccdc008c02f0300f100c3c303030ccd
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 814132477
noncomputable def c1502tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0313cc33f30c3c0c7f00c000c3f0300c030330c
noncomputable def c1502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f002f000830023c00bf0cd3c3c7f0f13c334c002
noncomputable def c1502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1502tll c1502tlr
noncomputable def c1502trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3e0c0f8f03efc0fbc0c23cc0bf30230308003e
noncomputable def c1502trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcccc33333ccccf0333f0fbfc3e0c0cff033
noncomputable def c1502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c1502trl c1502trr
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1502t⟩
theorem c1502tll_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tll.values = true := by
  decide +kernel
theorem c1502tlr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tlr.values = true := by
  decide +kernel
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1502tll c1502tlr (by decide +kernel) c1502tll_closed c1502tlr_closed
theorem c1502trl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trl.values = true := by
  decide +kernel
theorem c1502trr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trr.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c1502trl c1502trr (by decide +kernel) c1502trl_closed c1502trr_closed
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 814148477
noncomputable def c1503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008ccdf337002f0c40f100c3c303033c0d
noncomputable def c1503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf30cf8f3e00f8c3ef0fbf3e
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1503t⟩
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tl.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tr.values = true := by
  decide +kernel
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 1134132477
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf33c30b3023c0803ec0080f10334c0c00c03303c30c02
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 1134156477
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf3300f8f02c308c3330080cdc008f0c00c0c0c03c7302
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 1134220477
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc403f10cfc4f3f13c333f0cc000c0300c0c33000f1
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33033300fbc03e0c0cc3002303f7c0fd30008003e
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 1134228477
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008002c0080f100c0c0c3c300fd
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc03e30cc3c2cc08f02c30b3c2
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 8942084477
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc0cf00f8f02c308c3330080f1c008c0c00c03303c33302
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 21742084477
noncomputable def c1509tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2bd404e5b61ef79ab9534015404e5b600579ab95342bde0ae54d1ef782b95342bde6ae54d1ef78139534015e04e54d0af78139534000a0ae5430000000018000006ae4600002800050c000a6ae543005782b9534
noncomputable def c1509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef7a72d7a9015e9cb5ea4af7a72d7a900015c8ca05ef500dbb740000000ca04002a72d7a90154036edd0af5001bb747bd4006edd1ef502b96d801540ae5b60af502b96d80154006edd0af500dbb74
noncomputable def c1509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127352272600) c1509tll c1509tlr
noncomputable def c1509trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaab0000eee2bd40357b99ef500d5ee67bd40057b980550015ee62bd40057b9805500d5ee62bd40027b9800000d0996000a001a0a9ef7d72d7a9015f5cb5ea4af7d72d7a901540000c09ef50009ee6
noncomputable def c1509trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1eab0015cf77aac00273dcaab0015cf77aba001b75deae8000dd72aba001b75caab0009cf70000035733deae8000da70026001ab0d56e80004832aac001bbb9eab0006eee55ba0002a6caae8000dd7
noncomputable def c1509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107486768878) c1509trl c1509trr
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762501033) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x35720ae409c80d5002a00240030000), (unpackWindows 10 3 5 0x1eab15567bde57bc057bdea2bd402a80028000), c1509t⟩
theorem c1509tll_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tll.values = true := by
  decide +kernel
theorem c1509tlr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tlr.values = true := by
  decide +kernel
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127352272600) c1509tll c1509tlr (by decide +kernel) c1509tll_closed c1509tlr_closed
theorem c1509trl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509trl.values = true := by
  decide +kernel
theorem c1509trr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509trr.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107486768878) c1509trl c1509trr (by decide +kernel) c1509trl_closed c1509trr_closed
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762501033) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 23022084477
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc403f10cfc4f3f13c333f0cc000c0300c0c33000f1
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ffcc0cc00ff303ffc03e0c008003e300f83033
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 116556477
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030ccc3f303f000c00f033c0ff0
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f0fecff803e0f37002300b03e
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 180556477
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c00f033c0c0c
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f0fecff803e0f37002300b03e
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 244556477
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c0083f13f300f10f34c0c3c30cf000c00f03fc0ccc
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0c0f33e00fb03ec3fb0c20f08f020c0b302030b3c2
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 436556477
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f34ccc3f300f13fc0c0c00c00f033c0f0c
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0c0f03eccfb0fec30b3c2300b3023c0803e
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 500556477
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4fcc3c30ccc00c4cf03fc0f3000c0c3003c0c0c
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0c0f33e00fb03ec3f8f02c308c020f37002cc0b3c2
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 564556477
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf340023f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0c0f03eccfb0fec30b3c2300b3023c0803e
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 628556477
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf370023f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0f33ec3fb3fecf0803ecc08f02c30b03e
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 756556477
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c00f033c0c0c
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf0fecff803e0f37002300b03e
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 884556477
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300230083f13f300f10f34c0c3c30cf000c00f03fc0ccc
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83330cfb33ec3f8fc200f8cc23c0b0c2cf0b03e
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 1076556477
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f34ccc3f300f13fc0c0c00c00f033c0f0c
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0ccf03eccfb0fec30b3c2300b3023c0803e
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 1140556477
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f34ccc3f300f13fc0c0c00c00f033c0f0c
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0ccf03eccfb0fec30b3c2300b3023c0803e
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 1204556477
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c0083f13f300f10f34c0c3c30cf000c00f03fc0ccc
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8333c0fb33ec3fb0c2cf08f020c0b302030803e
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 1268556477
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf370023f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f3c3fb3fe0ccc03ec0fb0c2cc08f02cf0b33e
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 116636477
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc03c40cc33303cc0fc0ff000c00f033c0c0c
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0fe0ffb3fe00fb03e0ff700230080fe
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 180636477
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4ff000c00f033c0c0c
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0fecff803e0ff7002300b03e
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 244636477
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ccc3f300f10fc0ff000c00f033c0c0c
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3f83fecffb03ec008c0200f80fe
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 436636477
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43fd3330fcc03c4ff030300f000c033033c0f0c
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0f0f03eccfb0fec30b3c2300b3023c0803e
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 500636477
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13330fcc0cc4ff000c00f033c0c0c
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0fecff803e0ff7002300b03e
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 564636477
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff40023f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83c3c0fb33ec3fb0c2cf0b30230083023c0803e
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 628636477
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff70023f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3c3c3fb3fe000c03ec0fb0c2cc08f02cf0b33e
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 756636477
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c00f033c0c0c
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0fecff803e0ff7002300b03e
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 884636477
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ccc0f30fcc0fc0ff000c00f033c0c0c
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcccfe0ffb3fec0f80fec008c0200fb0fe
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 1076636477
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030ccc3f303f000c00f033c0ff0
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0fecff803e0ff7002300b03e
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 1140636477
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c00f033c0c0c
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0fecff803e0ff7002300b03e
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 1204636477
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c0083f13f300f10ff4c0c3c30cf000c00f03fc0ccc
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f3c0fb33ec3f83c2cf08f020c0b302c30803e
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 1268636477
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c00f033c0c0c
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0fecff803e0ff7002300b03e
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 55684477
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x300803e03c40303033002
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 126084477
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c008c0200f80f100c000c3030002
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 190092477
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0200f800d00c0c0c03c7002
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 190100477
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c0cdc008c0200c40f100c0c30303000d
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 190108477
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c008c0200f800d00c0c0c03c4002
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 190132477
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0200f800d00c0c0c03c7002
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 190140477
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300803e0f3400d03370020cc4c0c00c4cf000c0c303fc00f1
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 190148477
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c008c0200f800d00c0c0c03c4002
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 190156477
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303030c03ec008c02000c0f10034c0c00c0c3000c40cd
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 190172477
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f002300803e03c403d00c0c3030300fd
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 190180477
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf7f031003c4300c000c0f030fc0c03031
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c3002000fbf0fdfc0f430fd3c3f4c002
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 190188477
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0200f803d00c0c0c03c7002
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 190212477
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703d3f300f10fc4ff03030cf000c00f00fc0ccc
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f0fecff80c3300803e0ff73fdc00b03e
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 190220477
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0200f803d00c0c0c03c7002
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 190228477
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f0c200f8f020c0b302030b0020cf400203c40303030f0c00f4c02
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 190236477
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0200f803d00c0c0c03c7002
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 254084477
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3300803e03c40303033002
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 7998084477
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e030f00200c0c0c03c4c02
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 22078084477
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e030f00200c0c0c03c4c02
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 446084477
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80c3cc08f02c3080f1c008c0c00c03303c30c02
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 510092477
noncomputable def c1557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c3cdc008c02033033100c0cf030300f1
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1557t⟩
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  decide +kernel
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 510100477
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf80c3c0080cd0f34c0203c40310cc4cf000c0c30303000d
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 510108477
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303f8c0200f83fe0f3433103c4ff000c0cf03033002
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 510132477
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f0c0cc4ff000c033033c0c0c
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3c200f8f02c008c02cc0b0c2
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 510140477
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c3cdc008c02303033100c0cf03fc00f1
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 510148477
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x20cc40f10f34c0c00c0cf03fc0f0c
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3c200f8f023008302cc0b0c2
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 510156477
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3c200f8303cc08f020f37002300b0c2
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 510172477
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc300fb002300b03e0cf433103c4c0c00c0cf033303fd
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 510180477
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f40331003c4300c000c3f0300c3c3f031
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c3002000f803fd0c3f4f0fdfc3f4c002
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 510212477
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf43fd03c4fcc0cc43f13c30ff03030cf000c00f00fc0ccc
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0f3feccfb0fe030f3c200f8f02300b302c30b03e
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 510220477
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdc0083f10cc40f10cf4f0c3330ff000c0cf03030fcc
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3c3fb3fe030c03ec0fb0c2cc08f02cf0b33e
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 510228477
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x20cc40f10ff4c0c00c0cf03fc0f0c
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30f0b3c200f8f023008302cc0b0c2
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 510236477
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c3c008c0200f833103c4ff000c0cf030303fd
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 574084477
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e030cf020c0b302c308002c008f0c00c0c0c03c4c02
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 638084477
noncomputable def c1571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303030c03e3c0b0c2000f0023008f0c00c0c0c03c7302
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1571t⟩
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  decide +kernel
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 766084477
noncomputable def c1572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3300803e03c40303033002
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1572t⟩
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  decide +kernel
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 830100477
noncomputable def c1573tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c031f00c4300c000c03030cc0c00031
noncomputable def c1573tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0337f00d00337300d00037000d0c034f00d
noncomputable def c1573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1573tll c1573tlr
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cf30f33c3cfc0f3c03ccc0f30c3cfc03ec00f8c03ecc00bc0cd300083002000f800f3
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1573t⟩
theorem c1573tll_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tll.values = true := by
  decide +kernel
theorem c1573tlr_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tlr.values = true := by
  decide +kernel
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1573tll c1573tlr (by decide +kernel) c1573tll_closed c1573tlr_closed
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 830108477
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0200f8c0d00c0c0c03c7002
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 830132477
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf002300803e03c4c0d00c000c3030002
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 830140477
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc0200f83cd30340cdc0080f100c43313fc003030c0cf0303000d
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 830148477
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0200f8c0d00c0c0c03c7002
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 830180477
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf800f330008f0fdfc3f430020c0f7f031003c4300c000c3f0303c0c7f03d
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 830212477
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c008c0200f80f100c0c0c0330c3d
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 830220477
noncomputable def c1580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f40fd3f300f100c0c0c33303f1
noncomputable def c1580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcf0fecff80f3300803e3ff7ffdc00b03e
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1580t⟩
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  decide +kernel
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 830228477
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0fe300803e0ff8cfd3ff40f100c0c0c30f7002
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 8574084477
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80f300f8f02c308c3e30080f1c008c0c00c03303c33302
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 21374084477
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe30fbc3e00fb002300b03e03c43cc3f30c0c00c03f033303f1
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3f33fcccff03ccffefff83fe33fbcfecff8cf3
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 8638084477
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc0200f80f303c400200c000c3033002
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 21438084477
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f300803e03cc0f100c0c0c0333002
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 1086084477
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080f10fc700233303cc00c03f03030fcc
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fcc3fec0f80fec3fb3fe
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 1150092477
noncomputable def c1587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333cc03ec008c02c0f80f10fc40cc00c0c0c33303cd
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  decide +kernel
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 1150100477
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf03e03ccc020f3700200f800d03c43f1333003030c0c0c00c40cd
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 1150108477
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020fc43cdc008fcc00c0c0c33300f1
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fcc3fec0f80fec3fb3fe
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 1150132477
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300230080f10fc43cd3c30ccc00c03303030fcc
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcf0fecff80f300fb03e3c0b0c2cf0b33e
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 1150140477
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f3033103c4c0c00c0cf03fc0ccc
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff80f333cf03ec008c0200fb0fe
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 1150148477
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30083020f34002c008fcc03c4f0c00c0c0c33303f1
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcf0fecff80f300fb03e3c0b0c2cf0b33e
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 1150156477
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02cc083f10f370023330fcc00c0c0c3c300f1
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcf3fe0ccc0f3c0fb33ec30b3c200fb0fe
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 1150172477
noncomputable def c1594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf3300803ec0f83f10ff4ccc00c0c0c03c7002
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1594t⟩
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  decide +kernel
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 1150180477
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03d003c403f13c0f430cc000c3f0300c033f031
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3000f8c03e003ccc0023c3f7f0fd00ff43002
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 2) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 2) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 2) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 1150212477
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40f10fc4ccc00c03f03030fcc
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0f333cf0fe300803ec0fb3fe
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 1150220477
noncomputable def c1597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc0f333cf0fe00fb03ecffb0020fc43fd3f300303030ccc03c4c02
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1597t⟩
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  decide +kernel
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 1150228477
noncomputable def c1598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30083020ff4002c008fcc03c4f0c00c0c0c33303f1
noncomputable def c1598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3c3fb3fe03cc03ec0f83c23c0b0c2cf0b33e
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1598t⟩
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  decide +kernel
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 1150236477
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0083f10ff4fcc00c0c0c33300f1
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcf3fe00fb03ec3f80f3
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 1214084477
noncomputable def c1600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cf0803ec30b3023c083c23008002c008f0c00c0c0c03c4302
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1600t⟩
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  decide +kernel
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 1278084477
noncomputable def c1601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03e03cf00200c0c0c03c4c02
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1601t⟩
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  decide +kernel
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 155068477
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03000f003c00b0cd000800ec3c703103c4c0c00c0c3000c40cd
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 187068477
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0c03e030b0c2300f0cdc3c40cdc0c403030c0c0c03c7002
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 10369476477
noncomputable def c1604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc00cc03c00b0cd0008003c3c703103c4c0c00c0c3000c40cd
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1604t⟩
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  decide +kernel
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 23169476477
noncomputable def c1605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3033c0cc03030b0c20c0f0cdc3c40cdc0c403030c0c0c03c7002
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1605t⟩
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  decide +kernel
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 129492477
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0f10cc33330c300c733300c0300330000c330300ccc3300c
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303ccc0cccc20c00f300333334c002333c4c0cd03334c0c2
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 1409508477
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1ccc30c031003c4300ccc0300330000c33030c0cc0330c
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3303f30030cc0f3303ccc08c0c230334c0020cc083003
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 2689508477
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf310c030c03100cc433f0000c330300c3c03ff0
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f03c0830030300cc0023033403cd03f343302
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 3969508477
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c03100cc40f310cfc03ff0000c330300c3c0300c
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f03c0830030300c030200f340fcd300083302
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 5249508477
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030303cc0020cc083003300c400f1000c330300c030c0cd
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 7809508477
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00c0c0f0fc08330233c08300333008cfcd30008cccd003c4c0cd30f34c302
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 9089508477
noncomputable def c1612tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf0cf3c33f300c3c330f00f0c33c30000c03030cc0c33330
noncomputable def c1612tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc4c031330c403310c0303c0cccfc03ff0cffc00031
noncomputable def c1612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1612tll c1612tlr
noncomputable def c1612trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30008c3cd03f34cfcd30334cccd33cc400f10033403cd
noncomputable def c1612trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c30030300c3c0303c08cf0200c08c3020cc083f02
noncomputable def c1612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c1612trl c1612trr
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1612t⟩
theorem c1612tll_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tll.values = true := by
  decide +kernel
theorem c1612tlr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tlr.values = true := by
  decide +kernel
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1612tll c1612tlr (by decide +kernel) c1612tll_closed c1612tlr_closed
theorem c1612trl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trl.values = true := by
  decide +kernel
theorem c1612trr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trr.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c1612trl c1612trr (by decide +kernel) c1612trl_closed c1612trr_closed
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 10369508477
noncomputable def c1613tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c03cf00fcc33f300c3c33c300ccc33030000c030300f0c33330
noncomputable def c1613tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc4c331300c40c31330c4300c0f0303ff00cfc333f0cffc00031
noncomputable def c1613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1613tll c1613tlr
noncomputable def c1613trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x8c00230f340fcd33f340ccd3333400cd33cc400f13033403cd
noncomputable def c1613trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c030303c00030c00c0c0303c08cf0200c08c3020cc083f02
noncomputable def c1613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c1613trl c1613trr
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1613t⟩
theorem c1613tll_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tll.values = true := by
  decide +kernel
theorem c1613tlr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tlr.values = true := by
  decide +kernel
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1613tll c1613tlr (by decide +kernel) c1613tll_closed c1613tlr_closed
theorem c1613trl_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613trl.values = true := by
  decide +kernel
theorem c1613trr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613trr.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c1613trl c1613trr (by decide +kernel) c1613trl_closed c1613trr_closed
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
