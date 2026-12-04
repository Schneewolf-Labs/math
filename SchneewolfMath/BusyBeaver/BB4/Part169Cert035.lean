import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1423M : Machine 4 := unpackMachine4 1036181397
noncomputable def c1423tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf0cf3c0ccf0033c30cf0f33c3c0f00c3c300f0000c000f0303c330f0
noncomputable def c1423tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f10033300cc000c7c3f00cfc303f0ff3c003f030fc333f0
noncomputable def c1423tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1423tlll c1423tllr
noncomputable def c1423tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fc7cff1fcfc40ff1c3fc433f1ccfc4c3f100fc703f1f0fc4f3f1
noncomputable def c1423tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03340ccd0033700cd30337000d00c37fff1cffc4fff100037030d
noncomputable def c1423tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1423tlrl c1423tlrr
noncomputable def c1423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1423tll c1423tlr
noncomputable def c1423trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fcd33f37f3cdccf34f3cd03f34c3cdf0f3403cd33337cccdc0f3433cd
noncomputable def c1423trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0038c00e033cb0cf2333c800f2c03c8c032000cb00320c0c8c0f2
noncomputable def c1423trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c1423trll c1423trlr
noncomputable def c1423trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc338ccce0c33b30ce3c338330e30338c30e0c03b030ef0c3bc0ce
noncomputable def c1423trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccfc333fcf380333c0ccc33ceccf38fcce0f33b3cceff338f3ce
noncomputable def c1423trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249038) c1423trrl c1423trrr
noncomputable def c1423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1423trl c1423trr
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1423t⟩
theorem c1423tlll_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tlll.values = true := by
  decide +kernel
theorem c1423tllr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tllr.values = true := by
  decide +kernel
theorem c1423tll_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1423tlll c1423tllr (by decide +kernel) c1423tlll_closed c1423tllr_closed
theorem c1423tlrl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tlrl.values = true := by
  decide +kernel
theorem c1423tlrr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tlrr.values = true := by
  decide +kernel
theorem c1423tlr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1423tlrl c1423tlrr (by decide +kernel) c1423tlrl_closed c1423tlrr_closed
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1423tll c1423tlr (by decide +kernel) c1423tll_closed c1423tlr_closed
theorem c1423trll_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trll.values = true := by
  decide +kernel
theorem c1423trlr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trlr.values = true := by
  decide +kernel
theorem c1423trl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c1423trll c1423trlr (by decide +kernel) c1423trll_closed c1423trlr_closed
theorem c1423trrl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trrl.values = true := by
  decide +kernel
theorem c1423trrr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trrr.values = true := by
  decide +kernel
theorem c1423trr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249038) c1423trrl c1423trrr (by decide +kernel) c1423trrl_closed c1423trrr_closed
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1423trl c1423trr (by decide +kernel) c1423trl_closed c1423trr_closed
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 1100181397
noncomputable def c1424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c40310cc43cc03330cccf30ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c1424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf37ccd0f370cdcc340cd333700dffc400dcfc4cf1f3c43f13fc430d
noncomputable def c1424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1424tll c1424tlr
noncomputable def c1424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec03b3f233c83f23fc80f2ccc8f3230cbfcd00cb0320ccb0f2
noncomputable def c1424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccffcecf38fce0ccfccec338ccefc3830ecc38f0e03383ce
noncomputable def c1424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1424trl c1424trr
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1424t⟩
theorem c1424tll_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tll.values = true := by
  decide +kernel
theorem c1424tlr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tlr.values = true := by
  decide +kernel
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1424tll c1424tlr (by decide +kernel) c1424tll_closed c1424tlr_closed
theorem c1424trl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424trl.values = true := by
  decide +kernel
theorem c1424trr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424trr.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1424trl c1424trr (by decide +kernel) c1424trl_closed c1424trr_closed
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 1164181397
noncomputable def c1425tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1f29a00735d804086000001404529a0001dd687ca68000775a0529a00735d8000000e5d54d00a7ca0001dd680000000000c0102180001ce1400014000774a1f7ca0001dd68
noncomputable def c1425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1f7ca00775f6900528735d7da5f7df00775f290052801dd7da4a7ca00775f6914a7c01dd7ca5f29f00775f2900001755314040000007750150102000006074a7df00775f29
noncomputable def c1425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1425tll c1425tlr
noncomputable def c1425trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1f29a00001a1e0004073975488000500000a0e29f2800006879f7ca00001a1e0052800001c09f29a000007027df28735d7da400100001c8752181400001c08a69a00000702
noncomputable def c1425trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1f29f00734a760102001ce5d8ca7df0001ca767df7c000729d8529f00734a7614a6801ce8178529f0001ca7629a80000734e8000539754a4e0052873976959f29f0001ca76
noncomputable def c1425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184486025353782) c1425trl c1425trr
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184486509109097) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x1ce5ce5d50073801cd0001c0000), (unpackWindows 14 3 6 0x7df7ca7df7ca7c529f7ca68529a4086000107df28a7ca005280408000140000), c1425t⟩
theorem c1425tll_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tll.values = true := by
  decide +kernel
theorem c1425tlr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tlr.values = true := by
  decide +kernel
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1425tll c1425tlr (by decide +kernel) c1425tll_closed c1425tlr_closed
theorem c1425trl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425trl.values = true := by
  decide +kernel
theorem c1425trr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425trr.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184486025353782) c1425trl c1425trr (by decide +kernel) c1425trl_closed c1425trr_closed
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184486509109097) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 1228181397
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd033340cf100034030d003300031000c030f00cfc000f1
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc330e00ccc0cf3303c8ccf203f34c0320c0c8300e
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 1292181497
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c403103c70f1f3c00fc00c303033c30fc
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e303f03230c8c0ecf34fcd03370cd0f37fcd
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 14092181497
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c40f1c3c40fc00c3c3033c30fc
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc32303b3cd0334ccd0f37032
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 76181597
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c30f3703230c80f100340fc00c0cf000c40cd
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 140181597
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c30f3703230c80f100340fc00c0cf000c40cd
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 204181597
noncomputable def c1431tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc40fcc3f0cf000c00f0c3c3cf0
noncomputable def c1431tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33400d0334ff1c3c43f1cfc7ff1
noncomputable def c1431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1431tll c1431tlr
noncomputable def c1431trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc038c320038032cf34fcdff37032
noncomputable def c1431trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fcce033b0ce33383c3
noncomputable def c1431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1431trl c1431trr
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1431t⟩
theorem c1431tll_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tll.values = true := by
  decide +kernel
theorem c1431tlr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tlr.values = true := by
  decide +kernel
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1431tll c1431tlr (by decide +kernel) c1431tll_closed c1431tlr_closed
theorem c1431trl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431trl.values = true := by
  decide +kernel
theorem c1431trr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431trr.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1431trl c1431trr (by decide +kernel) c1431trl_closed c1431trr_closed
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 396181597
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd000c400f1033c43ff0000c00f300c3c000fc
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c333fc8300e0fc38303200f340fcd300c8c3f2
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 460181597
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cff23038c320f3703233c800d0cc40f10ff003033c00fc00c40cd
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 524181597
noncomputable def c1434tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4086000001405f7ca0001dd6829a30000775a0014a1cf85d6800000f5954d0057ca0001dd680000000000c0102180001cf1400014000774a1a7ca0001dd68
noncomputable def c1434tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7ca6801dd7cc5a7df00775f297df7c01dd7ca400053e175f290057c01dd7ca4a69f00775f290000165531404000000775015010200000607457df00775f29
noncomputable def c1434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1434tll c1434tlr
noncomputable def c1434trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7ca68000730f9f7ca00001a1e29a300000687800101cf5952268c6800001c08000500000a0e2181400001c08014a000007027ca6800001c09a7ca00001a1e
noncomputable def c1434trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x4080073d6637df7c000729d8015f1cf84a7615f2801cf6a1857df0001ca760052873d66958529a0073e15a29a7c000729d9a7df0001ca76
noncomputable def c1434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22504884814) c1434trl c1434trr
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 68719593589) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x1cf8473d63d65401cf0001c0000), (unpackWindows 16 3 6 0x7df7da7df15f7ca69f0057df29a40860001029a31f7ca69f2857ca005280408000140000), c1434t⟩
theorem c1434tll_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tll.values = true := by
  decide +kernel
theorem c1434tlr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlr.values = true := by
  decide +kernel
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1434tll c1434tlr (by decide +kernel) c1434tll_closed c1434tlr_closed
theorem c1434trl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trl.values = true := by
  decide +kernel
theorem c1434trr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trr.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22504884814) c1434trl c1434trr (by decide +kernel) c1434trl_closed c1434trr_closed
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 68719593589) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 588181597
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15428000382000003de0541050000a1d0020001d5760aa0000281000000006020aa0007794000a001eec00000003281
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x41403be54c0081df292b0000f94a50c0004a48403000a000183800021084030001242100c0004a52403
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085450114) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4a527ca477c8077ca48921084200038000), (unpackWindows 5 3 5 0x4154002008280028000), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085450114) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 780181597
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3c400dc0370fc00c7cf000c0cf003f00f1
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff330383f3cfcffcdc0cb3cdf3343cd3f34c32
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 844181597
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x337ff100373f1c3c43f13fc403103f30fc33c003003c30f0f3c00f1
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f338c0e33383f330c8032c0c8fcd0f373cdff3700e
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 1036181597
noncomputable def c1438tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff0f3fc330f003fc30ff0303c3c0f0000c000f0c03c030f0
noncomputable def c1438tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc400f1c03c403f1003f300fccffc0fff0fffc00031
noncomputable def c1438tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1438tlll c1438tllr
noncomputable def c1438tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc70ff133fc7cff13cfc7f3f1f0fc433f1ccfc40ff1
noncomputable def c1438tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3703cd30f37c3cd0033700cd3ffc7fff10003403cd
noncomputable def c1438tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1438tlrl c1438tlrr
noncomputable def c1438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1438tll c1438tlr
noncomputable def c1438trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c80032c00c8c032cff34ffcd33f37cfcd0ff37ffcd
noncomputable def c1438trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc338c0cef033830ce0c03800cec0038c00ef003b00ce
noncomputable def c1438trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1438trll c1438trlr
noncomputable def c1438trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3b33ce3cf3bf3ce30f3bc3cefc33803cec0f3833ce
noncomputable def c1438trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fcc03f3c0fccc3f3cff38ffce33f3bcfce0ff3bffce
noncomputable def c1438trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200654) c1438trrl c1438trrr
noncomputable def c1438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1438trl c1438trr
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1438t⟩
theorem c1438tlll_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tlll.values = true := by
  decide +kernel
theorem c1438tllr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tllr.values = true := by
  decide +kernel
theorem c1438tll_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1438tlll c1438tllr (by decide +kernel) c1438tlll_closed c1438tllr_closed
theorem c1438tlrl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tlrl.values = true := by
  decide +kernel
theorem c1438tlrr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tlrr.values = true := by
  decide +kernel
theorem c1438tlr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1438tlrl c1438tlrr (by decide +kernel) c1438tlrl_closed c1438tlrr_closed
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1438tll c1438tlr (by decide +kernel) c1438tll_closed c1438tlr_closed
theorem c1438trll_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trll.values = true := by
  decide +kernel
theorem c1438trlr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trlr.values = true := by
  decide +kernel
theorem c1438trl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1438trll c1438trlr (by decide +kernel) c1438trll_closed c1438trlr_closed
theorem c1438trrl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trrl.values = true := by
  decide +kernel
theorem c1438trrr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trrr.values = true := by
  decide +kernel
theorem c1438trr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200654) c1438trrl c1438trrr (by decide +kernel) c1438trrl_closed c1438trrr_closed
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1438trl c1438trr (by decide +kernel) c1438trl_closed c1438trr_closed
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 1100181597
noncomputable def c1439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103f30fc00c4cf000c00f0c3c3cf0
noncomputable def c1439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f37ff10fc73f13fc400d
noncomputable def c1439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1439tll c1439tlr
noncomputable def c1439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cec038c0e0338c32ff34032c0c800e
noncomputable def c1439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccfcef3383cecf3bfce
noncomputable def c1439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1439trl c1439trr
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1439t⟩
theorem c1439tll_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tll.values = true := by
  decide +kernel
theorem c1439tlr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tlr.values = true := by
  decide +kernel
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1439tll c1439tlr (by decide +kernel) c1439tll_closed c1439tlr_closed
theorem c1439trl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trl.values = true := by
  decide +kernel
theorem c1439trr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trr.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1439trl c1439trr (by decide +kernel) c1439trl_closed c1439trr_closed
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 1164181597
noncomputable def c1440tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x408600000140607ca0001dd686a030000775a000003d7553400000000000c0102180001cf1400014000774a1f7ca0001dd68
noncomputable def c1440tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x40000721d5a81f00775f2929a8001dd7cc5f7df00775f290000175531404000000775015010200000607607df00775f29
noncomputable def c1440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1440tll c1440tlr
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x102001cf5d8e07df0001ca766a07c000729d8529a0073e05e00014f5d52938014a1cf5da567df7c000729d800101cf5d52281f2800006879a80c00001a1e0001400002838014a000007027ca6800001c0a031a000007027df2800006878a6a00001cc3e
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 147356032960258) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x73d73d75401cf0001c0000), (unpackWindows 14 3 6 0x29a81a81f81f7df7df14a69021800041a80c81f29f7ca005280408000140000), c1440t⟩
theorem c1440tll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tll.values = true := by
  decide +kernel
theorem c1440tlr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlr.values = true := by
  decide +kernel
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1440tll c1440tlr (by decide +kernel) c1440tll_closed c1440tlr_closed
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 147356032960258) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 1228181597
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383f30f3703230c80f100340fc00c0cf000c40cd
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 1292197357
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0e033ccf2c0c8c323fc80f100c4331033003033c000c0f303cd
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 2636197217
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8c0e000c00d00c0cf003c43cd
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 2764197217
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc400d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf333bcce000f032c03bfcdcf34fcd00c8c0e
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 2828197217
noncomputable def c1445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8c0e000c00d00c0cf003c43cd
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1445t⟩
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  decide +kernel
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 2956197217
noncomputable def c1446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8c0e000c00d00c0cf003c43cd
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1446t⟩
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  decide +kernel
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 3084197217
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc400d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf333bcce000f032c03bfcdcf34fcd00c8c0e
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 3148197217
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8c0e000c00d00c0cf003c43cd
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 3468197217
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3400d0f340f100c0cf0f3c30f1
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc33033c033ff370323038c33
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 3596197217
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc400d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf333bcce00cf032c03bfcdcf34fcd00c8c0e
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 3660197217
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8c0e00cc00d00c0cf003c43cd
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 3724197217
noncomputable def c1452tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c403f1f0fc303f030fc000f1cc3c3c0f00c3c300f0000c000f0303c003f0
noncomputable def c1452tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff13ffc7cff1c3fc4cff10ffc4f3f1fcfc433f130fc7c3f1ccfc40ff1
noncomputable def c1452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c1452tll c1452tlr
noncomputable def c1452trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ef003b00f2300c800f2c003bc3cd000cb03cd0003403cd30f370032
noncomputable def c1452trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033ff3ceccf38f3ce000ccf0cefc33830ce3033bc0cecc33833ce
noncomputable def c1452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1452trl c1452trr
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1452t⟩
theorem c1452tll_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tll.values = true := by
  decide +kernel
theorem c1452tlr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tlr.values = true := by
  decide +kernel
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c1452tll c1452tlr (by decide +kernel) c1452tll_closed c1452tlr_closed
theorem c1452trl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452trl.values = true := by
  decide +kernel
theorem c1452trr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452trr.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1452trl c1452trr (by decide +kernel) c1452trl_closed c1452trr_closed
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 3788197217
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc00cf000cc00f300fcc03cd300c800f1000c030f000034300e
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 5196197217
noncomputable def c1454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038003003c3cd00c0cf003c7032
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1454t⟩
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  decide +kernel
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 5644197217
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43cd0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cff338003003f00e30380323f37fcdc0c8cce
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 5836197217
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033f032303803303c40cd00c0c3033c03cd
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 6284197217
noncomputable def c1457tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1457tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cf34fcdff37ff10fc73f13fc43cd
noncomputable def c1457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1457tll c1457tlr
noncomputable def c1457trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce333b00e03cb0f20038c0e
noncomputable def c1457trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c033cf38fceff3800f
noncomputable def c1457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1457trl c1457trr
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1457t⟩
theorem c1457tll_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tll.values = true := by
  decide +kernel
theorem c1457tlr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tlr.values = true := by
  decide +kernel
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1457tll c1457tlr (by decide +kernel) c1457tll_closed c1457tlr_closed
theorem c1457trl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457trl.values = true := by
  decide +kernel
theorem c1457trr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457trr.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1457trl c1457trr (by decide +kernel) c1457trl_closed c1457trr_closed
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 8972197357
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c8ff230380f10f343cc00c0cf00cc7032
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 10252197217
noncomputable def c1459tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281ad50001e702a8800079c0015003de700b5400079c0000000006000001d4f180000a001e68115400079c0
noncomputable def c1459tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x115400f3ac1ad6a03cea840029ef3aa12d5003ceb04b5a80f3aa1000003cd85405a80f3aa1aa2a03cea8515a80f3aa1
noncomputable def c1459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43922049) c1459tll c1459tlr
noncomputable def c1459trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa880007baa4550000207ab54000081eaa200002078002800040e01500000e0aa88000038244200000e080029d4f40e
noncomputable def c1459trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x18001d53c05a80f744e2d50001e17915a800744e015003aa0faa8a800744e2d6a001d13ab5a800744e
noncomputable def c1459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 960434) c1459trl c1459trr
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977487076033) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73a9e03a80038000), (unpackWindows 12 3 5 0xad6a8ad4b5ad515016b5442b5422a82d5002a00028000), c1459t⟩
theorem c1459tll_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tll.values = true := by
  decide +kernel
theorem c1459tlr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tlr.values = true := by
  decide +kernel
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43922049) c1459tll c1459tlr (by decide +kernel) c1459tll_closed c1459tlr_closed
theorem c1459trl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459trl.values = true := by
  decide +kernel
theorem c1459trr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459trr.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 960434) c1459trl c1459trr (by decide +kernel) c1459trl_closed c1459trr_closed
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977487076033) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 11660197217
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0e0c0c3cd00c0cf003c7032
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 11916197217
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3c3b3f23038303ccc83cdc0c8ff000c0cf003c70f2
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 12044197217
noncomputable def c1462tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810000e38ca0515400f99c00150755e700b5400f99c0ad5003e670115400079c0ad50001e70000280079a00000000060000029c71802d50001e702a8800079c0
noncomputable def c1462tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad6a7ccea84b5400f3ac1aa2a7ccea84b5a9f33aa1456a7ccea86b5a80f3aa1000aabcea84b5a80f3aa1016a03cea86a8a80f3aa1456a03cea8405a9f33aa1
noncomputable def c1462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996885) c1462tll c1462tlr
noncomputable def c1462trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x150753a07aa880007caa4550000207ab54000081eaa2000020780001d4e382000a000103aa880000382ad5003ceb04054000038244200000e08002a9c740e
noncomputable def c1462trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3a9ccc006000754fad6a03e5138b5400ea85ead50001e19805a9d5744e2d6a03e513915a800744eaa2a001d138b5a800744ead6a001d13915a80f944e
noncomputable def c1462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723702950842) c1462trl c1462trr
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1190780680897) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3e4eab9d4e01d4a71c0038000), (unpackWindows 12 3 5 0xad6a8ad4b5ad515016b5442b5422a82d5002a00028000), c1462t⟩
theorem c1462tll_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tll.values = true := by
  decide +kernel
theorem c1462tlr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tlr.values = true := by
  decide +kernel
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996885) c1462tll c1462tlr (by decide +kernel) c1462tll_closed c1462tlr_closed
theorem c1462trl_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462trl.values = true := by
  decide +kernel
theorem c1462trr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462trr.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723702950842) c1462trl c1462trr (by decide +kernel) c1462trl_closed c1462trr_closed
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1190780680897) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 12300197217
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37cf10f340f100c0cf0f3c0cf1
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ff33033c333c0c8c0ef038f33
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 12556197217
noncomputable def c1464tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281ad50001e702a8800079c0015003e6760b5400079c0000000006000001d4f180000a001e68115400079c0
noncomputable def c1464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x115400f3ac1ad6a03cea840029f33aa12d5003ceb04b5a80f3aa1000003cd85405a80f3aa1aa2a03cea8515a80f3aa1
noncomputable def c1464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43922049) c1464tll c1464tlr
noncomputable def c1464trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8b0007caa4550000207ab54000081eaa200002078002800040e01500000e0aa88000038244200000e080029d4f40e
noncomputable def c1464trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x18001d53cb540007866000003a9eceb5a800744eaa2a001d138b5a800744e456a001d13805a80f944e
noncomputable def c1464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22549539646) c1464trl c1464trr
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977487076033) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf93a9e03a80038000), (unpackWindows 12 3 5 0xad6a8ad4b5ad515016b5442b5422a82d5002a00028000), c1464t⟩
theorem c1464tll_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tll.values = true := by
  decide +kernel
theorem c1464tlr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tlr.values = true := by
  decide +kernel
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43922049) c1464tll c1464tlr (by decide +kernel) c1464tll_closed c1464tlr_closed
theorem c1464trl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trl.values = true := by
  decide +kernel
theorem c1464trr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trr.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22549539646) c1464trl c1464trr (by decide +kernel) c1464trl_closed c1464trr_closed
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977487076033) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 12684197217
noncomputable def c1465tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca06a8800079c02a2003e6762a8800f99d84550001e702b5400079c00000000060000029e7180000a001e680a8800079c0
noncomputable def c1465tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45507cceb0515400f3ac1ad5003ceb040541f33ac1456a03cea86b5a80f3aa1000003cd854a8a80f3aa1aa2a03cea8405400f3ac1
noncomputable def c1465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63844993) c1465tll c1465tlr
noncomputable def c1465trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150753e079154000081ead50000207aa88000081e0000753ce08002800040e01500000e0aa88000038244200000e08002a9e740e
noncomputable def c1465trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x18001d53ea8a80f944e4550001e19800000ea7b3456a001d13ab5a800744e2a2003aacf8a8a800744eaa2a001d138a8a80f944e
noncomputable def c1465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1171183926442) c1465trl c1465trr
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977518795457) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7c9d4f01d4a79c0038000), (unpackWindows 11 3 5 0x15ad515ad5152a2b5440a8856a8455002a00028000), c1465t⟩
theorem c1465tll_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tll.values = true := by
  decide +kernel
theorem c1465tlr_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tlr.values = true := by
  decide +kernel
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63844993) c1465tll c1465tlr (by decide +kernel) c1465tll_closed c1465tlr_closed
theorem c1465trl_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465trl.values = true := by
  decide +kernel
theorem c1465trr_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465trr.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1171183926442) c1465trl c1465trr (by decide +kernel) c1465trl_closed c1465trr_closed
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977518795457) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 15436197217
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300303ff3cdc0c8c0ec3c4c0d00c0cf003c43cd
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 15564197217
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff333bccec00f032c03bfcdcf34fcd00c8c0e
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 15628197217
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c0ffc0c8c0e000cc0d0f340f100c0cf0c3c73cd
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 16268197217
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf34c0d0f340f100c0cf0f3c30f1
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303ff033ff370323038c33
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 16396197217
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c8c0ec0ccc0d00c0cf003c43cd
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 16460197217
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd33c7cf130340f100c0cf0f3c30f1
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fcc0e3f37fcdc0cbc0e
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 16652197217
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xffc0c8c0e03c403033c03cd
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 17996197217
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc3c4cf1f3c7cf000c303033c00f1
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fcc0e3f37fcdc0cbc0e
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 18636197217
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cdf3c00f100c3c3033c30f1
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0fcc3f03fcc33ff37032303bc33
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 23052197217
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a2003ceb640540000382856a03cea8400000f3615442a03cea86b5a80f3aa10000000ca06b5400079c0442c001e70000280079a0000000006000001d6f1808550001e7000002de3281
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b5a800744e0018001d73d10a800744e000003adec805400eb83e856a001d13ab54000081e442c00020780029d6f40e85a00000e08002800040e85500002078a880007b2e
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922725245826) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ade03ac0038000), (unpackWindows 10 3 5 0x110b56b5856a8854a8856a8855002a00028000), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922725245826) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 24716197217
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff303b0f2cfc8f0ec0c80f10f34cf000c03303fc3332
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 24844197217
noncomputable def c1477tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281ad50001e70110c00079c0015075de700b5400079c0000000006000002dc7180000a001e68215400079c0
noncomputable def c1477tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x540000382ad6a03cea84002aef3aa1aa2003ceb84b5a80f3aa1000003cd85405a80f3aa1442a03cea8615a80f3aa1
noncomputable def c1477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59650689) c1477tll c1477tlr
noncomputable def c1477trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a880007c2ead50000207910c000081e015075ba078002adc740e86200000e080001d6e382000a000103a154000081e
noncomputable def c1477trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x18001d73cb5400eb85e000003adcceb5a800744e442a001d138b5a800744e856a001d13805a9d7744e
noncomputable def c1477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723702954938) c1477trl c1477trr
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922725245826) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xebb9d6e01d6b71c0038000), (unpackWindows 13 3 5 0x2218ad6b0ad4b5aa215016b5442b5442a82d5002a00028000), c1477t⟩
theorem c1477tll_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tll.values = true := by
  decide +kernel
theorem c1477tlr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tlr.values = true := by
  decide +kernel
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59650689) c1477tll c1477tlr (by decide +kernel) c1477tll_closed c1477tlr_closed
theorem c1477trl_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477trl.values = true := by
  decide +kernel
theorem c1477trr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477trr.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723702954938) c1477trl c1477trr (by decide +kernel) c1477trl_closed c1477trr_closed
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922725245826) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 25356197217
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a2c03ceb840540000382b56a03cea8400000f3615ad6a03cea8516a80f3aa10000000ca06d5400079c045b0001e70000280079a0000000006000001d6f180ad50001e7000002de3281
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xeb7b30018001d73ed5a800744e015003aecfab5a800744e45aa001d13ad54000081e45b000020780029d6f40eb6200000e08002800040ead500002078a8b0007c2e
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922725245826) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ade03ac0038000), (unpackWindows 10 3 5 0x116c151645ab6ad6b5adaa8ad5002a00028000), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922725245826) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 25484197217
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2a880000382442c03ceb840540000382b56a03cea8400000f3615ad6a03cea8616a80f3aa10000000ca06d5400079c085b0001e70000280079a0000000006000002de7180ad50001e7000003ce3281
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3adecc00600075cfb56a001d138a8800ebb3ead6a001d13a16a800744e015075be07ad54000081e85b00002078002ade740e000075bce08002800040ead50000207910b0007c2e
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3128883676034) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d6f01d6b79c0038000), (unpackWindows 11 3 5 0x10b6110b42d5b56b5ad4a885aa8ad5002a00028000), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3128883676034) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 12213217
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0ecccb0f2cfc80f10f34cf000c03303fc3032
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 1292221297
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03cf300c833f20c0380f31003c400cc000c030f003f3003cd
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 76221397
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x339c80f7ca9553203df2a699c80f7ca9000179b76840001ef0281000003de0576aa00f7ca9ce54001ef415450007bd0a654001ef400028007ba8000000006000001ef371400107bcdae00000003281
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce72001d5780005e6e4035532001d5781b500f7a4edaa8001d57a99c800755e00367bcd4da9950000a1ece540002878002800050ea2a80000e0b2aa00003825514000287800280f79c2
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bcc0038000), (unpackWindows 11 3 5 0x6f39cd3395533b5501b5672aa654aa280028000), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 140221397
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce7203df2a40041ef36b96d3203df2a400000f7815436803df2a699c80f7ca90000000ca069950007bd0ce54001ef400028007ba8000000006000001ef37146d14001ef400001ef0281
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x339c800755e000179b900db4c800755e021a03de9390da000755ea672001d57a9950000a1ece540002878002800050ea2a80000e0b2aa00003826d14000287800280f79c2
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bcc0038000), (unpackWindows 11 3 5 0x19ce699cb69943680437395532a6d1400200028000), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 204221397
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e0a99c80f7ca9ce7203df2a554a00f7ca9000136eca0400000f7815a53203df2a40000003281a654001ef433950007bd0000a001eea0000000018000007bcdc500005e6dda0a514001ef400001ef0281
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5e6e403ce72001d578002de6d56ea532001d578aaa00f7a4e5528001d57a99c800755e00107bcdaeb3950000a1e01547bce8da9450000a1ecaa80000e08002800050ea654000287800280f79c2
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097858) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73de779b40038000), (unpackWindows 11 3 5 0x19ce699cd29955285553395532aa51402a80028000), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097858) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 396221397
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0e3c3b3f2c3c8cf23fcb03203c43cd0f3003033c0ff00cc7332
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 460221397
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c833103c43cd03303cc00c0cf03fc0031
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fc8c0e3c38cf2ccc8f32c3cb3f2
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 524221397
noncomputable def c1487tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x554ddbbd00000000ca069955e6dbd0ce54001ef40b955e6dbd0ce5579b6f429450007bd02e54001ef400001ef3714000000006000003907180000a001eea29950007bd0
noncomputable def c1487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x299ccdb7ca9ce7336df2a694ccdb7ca9ce7203df2a405ccdb7ca92e7336df2a694c80f7ca92e7203df2a554a00f7ca900007bc0a0400000f7815017203df2a699c80f7ca9
noncomputable def c1487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34484865) c1487tll c1487tlr
noncomputable def c1487trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x33951ef3a36caa87bcdae80554dc8a1ea654000287b3950000a1e2aa979bb688002800050e000ae41d43b2aa000038201540000e0a8aa000038200013720e0a9450000a1e
noncomputable def c1487trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e5579ba9b80005e6e403a67379b557b39cde6d55e0173376d57a99c800755ece72001d57a94c800755ecaa803de93954a000755e2e72001d578b9cde6d55e
noncomputable def c1487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672102850) c1487trl c1487trr
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733445289) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4ddb01ee7bcef375e6d9b90e41c0038000), (unpackWindows 14 3 5 0x339cd3392e734a6405caa94caa99caa995172aa51402a80028000), c1487t⟩
theorem c1487tll_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tll.values = true := by
  decide +kernel
theorem c1487tlr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tlr.values = true := by
  decide +kernel
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34484865) c1487tll c1487tlr (by decide +kernel) c1487tll_closed c1487tlr_closed
theorem c1487trl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487trl.values = true := by
  decide +kernel
theorem c1487trr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487trr.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672102850) c1487trl c1487trr (by decide +kernel) c1487trl_closed c1487trr_closed
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733445289) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 588221397
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80f10f343cc00c0cf03fc0331
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0e000cff2c3c8cf2cfc8c0e
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 716221397
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038333c0c8cf23fc833103c4ff000c0cf00f303cd
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
