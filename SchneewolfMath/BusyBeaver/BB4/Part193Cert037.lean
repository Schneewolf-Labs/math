import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c3889M : Machine 4 := unpackMachine4 2571479477
noncomputable def c3889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03c70f103f4cfcf3f3c3000c0c30f0f3031
noncomputable def c3889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cff2ffcbc0ef3c83f2c0cbc3233cb3f2
noncomputable def c3889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3889tl c3889tr
noncomputable def c3889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3889t⟩
theorem c3889tl_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889tl.values = true := by
  decide +kernel
theorem c3889tr_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889tr.values = true := by
  decide +kernel
theorem c3889t_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3889tl c3889tr (by decide +kernel) c3889tl_closed c3889tr_closed
noncomputable def c3889 : VerifiedNonhalting4 := ⟨c3889M,
  GhostNGram.check_neverHalts c3889M c3889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3889t_closed)⟩
noncomputable def c3890M : Machine 4 := unpackMachine4 15371479477
noncomputable def c3890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f103f70fdf3f3c3100c0c3033f00f1
noncomputable def c3890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff038ccef33bff20fcb3f23fcb00e
noncomputable def c3890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3890tl c3890tr
noncomputable def c3890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3890t⟩
theorem c3890tl_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890tl.values = true := by
  decide +kernel
theorem c3890tr_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890tr.values = true := by
  decide +kernel
theorem c3890t_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3890tl c3890tr (by decide +kernel) c3890tl_closed c3890tr_closed
noncomputable def c3890 : VerifiedNonhalting4 := ⟨c3890M,
  GhostNGram.check_neverHalts c3890M c3890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3890t_closed)⟩
noncomputable def c3891M : Machine 4 := unpackMachine4 75519477
noncomputable def c3891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdc3f0cfc00c0c3003f3cfc
noncomputable def c3891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3ffc8c0e0fcb3f23fcbc0e
noncomputable def c3891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3891tl c3891tr
noncomputable def c3891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3891t⟩
theorem c3891tl_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891tl.values = true := by
  decide +kernel
theorem c3891tr_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891tr.values = true := by
  decide +kernel
theorem c3891t_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3891tl c3891tr (by decide +kernel) c3891tl_closed c3891tr_closed
noncomputable def c3891 : VerifiedNonhalting4 := ⟨c3891M,
  GhostNGram.check_neverHalts c3891M c3891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3891t_closed)⟩
noncomputable def c3892M : Machine 4 := unpackMachine4 139519477
noncomputable def c3892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c3892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc0ecfc8ff2ffc83c3
noncomputable def c3892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3892tl c3892tr
noncomputable def c3892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3892t⟩
theorem c3892tl_closed : every (GhostNGram.checkLocal c3892M c3892S 1) c3892tl.values = true := by
  decide +kernel
theorem c3892tr_closed : every (GhostNGram.checkLocal c3892M c3892S 1) c3892tr.values = true := by
  decide +kernel
theorem c3892t_closed : every (GhostNGram.checkLocal c3892M c3892S 1) c3892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3892tl c3892tr (by decide +kernel) c3892tl_closed c3892tr_closed
noncomputable def c3892 : VerifiedNonhalting4 := ⟨c3892M,
  GhostNGram.check_neverHalts c3892M c3892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3892t_closed)⟩
noncomputable def c3893M : Machine 4 := unpackMachine4 203519477
noncomputable def c3893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320fc80fdc3f4032f3f00f100c0c3033f30f1
noncomputable def c3893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3f0380ce3fcbff2003b0ce
noncomputable def c3893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3893tl c3893tr
noncomputable def c3893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3893t⟩
theorem c3893tl_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893tl.values = true := by
  decide +kernel
theorem c3893tr_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893tr.values = true := by
  decide +kernel
theorem c3893t_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3893tl c3893tr (by decide +kernel) c3893tl_closed c3893tr_closed
noncomputable def c3893 : VerifiedNonhalting4 := ⟨c3893M,
  GhostNGram.check_neverHalts c3893M c3893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3893t_closed)⟩
noncomputable def c3894M : Machine 4 := unpackMachine4 395519477
noncomputable def c3894tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430fcfc3f0ff3c000c330300fcf3ff3c
noncomputable def c3894tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0ff00e3cf0ff3f2f00c803f23cfc8f00e
noncomputable def c3894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c3894tl c3894tr
noncomputable def c3894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3894t⟩
theorem c3894tl_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894tl.values = true := by
  decide +kernel
theorem c3894tr_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894tr.values = true := by
  decide +kernel
theorem c3894t_closed : every (GhostNGram.checkLocal c3894M c3894S 2) c3894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c3894tl c3894tr (by decide +kernel) c3894tl_closed c3894tr_closed
noncomputable def c3894 : VerifiedNonhalting4 := ⟨c3894M,
  GhostNGram.check_neverHalts c3894M c3894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3894t_closed)⟩
noncomputable def c3895M : Machine 4 := unpackMachine4 523519477
noncomputable def c3895tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f2c0fc8c0fdf03f7c032cc3f000f1000c330300c3f300f1
noncomputable def c3895tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c33cf0c3f0ecfc3833c3c3c38cf0ef0fc8f00e03c3bcf0e
noncomputable def c3895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c3895tl c3895tr
noncomputable def c3895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c3895t⟩
theorem c3895tl_closed : every (GhostNGram.checkLocal c3895M c3895S 2) c3895tl.values = true := by
  decide +kernel
theorem c3895tr_closed : every (GhostNGram.checkLocal c3895M c3895S 2) c3895tr.values = true := by
  decide +kernel
theorem c3895t_closed : every (GhostNGram.checkLocal c3895M c3895S 2) c3895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c3895tl c3895tr (by decide +kernel) c3895tl_closed c3895tr_closed
noncomputable def c3895 : VerifiedNonhalting4 := ⟨c3895M,
  GhostNGram.check_neverHalts c3895M c3895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3895t_closed)⟩
noncomputable def c3896M : Machine 4 := unpackMachine4 715519477
noncomputable def c3896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c3896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc0ecfc8ff2ffc83f3
noncomputable def c3896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3896tl c3896tr
noncomputable def c3896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3896t⟩
theorem c3896tl_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896tl.values = true := by
  decide +kernel
theorem c3896tr_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896tr.values = true := by
  decide +kernel
theorem c3896t_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3896tl c3896tr (by decide +kernel) c3896tl_closed c3896tr_closed
noncomputable def c3896 : VerifiedNonhalting4 := ⟨c3896M,
  GhostNGram.check_neverHalts c3896M c3896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3896t_closed)⟩
noncomputable def c3897M : Machine 4 := unpackMachine4 843519477
noncomputable def c3897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320fc80fdc3f4032f3f00f100c0c3033f30f1
noncomputable def c3897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3f038cce3fcbff2c03bcce
noncomputable def c3897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3897tl c3897tr
noncomputable def c3897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3897t⟩
theorem c3897tl_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tl.values = true := by
  decide +kernel
theorem c3897tr_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tr.values = true := by
  decide +kernel
theorem c3897t_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3897tl c3897tr (by decide +kernel) c3897tl_closed c3897tr_closed
noncomputable def c3897 : VerifiedNonhalting4 := ⟨c3897M,
  GhostNGram.check_neverHalts c3897M c3897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3897t_closed)⟩
noncomputable def c3898M : Machine 4 := unpackMachine4 1035519477
noncomputable def c3898tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x190dd7b77e43bf75eddf936fdd7b77e43afc3af6f21e8f0ebdbc8823c3af6f236bf0ebdbc8dbf63af56f00038ebd5bc3bf63af56f2483800018000000000601e838000180000e000de5190d8ebd5bc
noncomputable def c3898tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1de00010391e9000040ef4900000e0a1b5d7b7cf93bd00000e08000006538201d75edf3e76f457b7cf964115edf3e7d240003a9d3bd0000ea776f40003a9d3bd15edf3e5fb5d7b7cf9
noncomputable def c3898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3898tll c3898tlr
noncomputable def c3898trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x21b78ebd45edafc000e559fb78ebd45e823c000e55990df6f962e7a3c000e558ebf00039563bf7dbe58bb6c876f9da2000fdbe58ba1b7f6f9da201dfdbe7689fb7f6f9da23b21dbe768b6fdf6f962e
noncomputable def c3898trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x47a401d7a8d7e90075ea37ede01d7a8e1b58075f7601de01d7a8e1b78075ea301d601d7ddb6f40075f76641001d7dd9fb657b7866db203af517807657b786686d95ede199fb58075f76
noncomputable def c3898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015775220830) c3898trl c3898trr
noncomputable def c3898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1643093427214) c3898tl c3898tr
noncomputable def c3898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xebdaf6e01d40018000), (unpackWindows 26 3 5 0x36bf1d7e823cf47990dedfb3bf6bf491e96d903b210dbdfb780ef86d8fdb0076436b7ed603afd243208dbd077a00038000), c3898t⟩
theorem c3898tll_closed : every (GhostNGram.checkLocal c3898M c3898S 2) c3898tll.values = true := by
  decide +kernel
theorem c3898tlr_closed : every (GhostNGram.checkLocal c3898M c3898S 2) c3898tlr.values = true := by
  decide +kernel
theorem c3898tl_closed : every (GhostNGram.checkLocal c3898M c3898S 2) c3898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3898tll c3898tlr (by decide +kernel) c3898tll_closed c3898tlr_closed
theorem c3898trl_closed : every (GhostNGram.checkLocal c3898M c3898S 2) c3898trl.values = true := by
  decide +kernel
theorem c3898trr_closed : every (GhostNGram.checkLocal c3898M c3898S 2) c3898trr.values = true := by
  decide +kernel
theorem c3898tr_closed : every (GhostNGram.checkLocal c3898M c3898S 2) c3898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015775220830) c3898trl c3898trr (by decide +kernel) c3898trl_closed c3898trr_closed
theorem c3898t_closed : every (GhostNGram.checkLocal c3898M c3898S 2) c3898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1643093427214) c3898tl c3898tr (by decide +kernel) c3898tl_closed c3898tr_closed
noncomputable def c3898 : VerifiedNonhalting4 := ⟨c3898M,
  GhostNGram.check_neverHalts c3898M c3898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3898t_closed)⟩
noncomputable def c3899M : Machine 4 := unpackMachine4 1163519477
noncomputable def c3899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f200c80fdc3f703203c4ffcfff0cfc00c0c30f3f30f1
noncomputable def c3899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccfceff3b3f30f3b0cef33bc0e003b00e033b3ce
noncomputable def c3899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3899tl c3899tr
noncomputable def c3899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3899t⟩
theorem c3899tl_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899tl.values = true := by
  decide +kernel
theorem c3899tr_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899tr.values = true := by
  decide +kernel
theorem c3899t_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3899tl c3899tr (by decide +kernel) c3899tl_closed c3899tr_closed
noncomputable def c3899 : VerifiedNonhalting4 := ⟨c3899M,
  GhostNGram.check_neverHalts c3899M c3899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3899t_closed)⟩
noncomputable def c3900M : Machine 4 := unpackMachine4 78567477
noncomputable def c3900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00f3f23fcbff203c70f100c0cfcf3f03f2
noncomputable def c3900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3900t⟩
theorem c3900t_closed : every (GhostNGram.checkLocal c3900M c3900S 1) c3900t.values = true := by
  decide +kernel
noncomputable def c3900 : VerifiedNonhalting4 := ⟨c3900M,
  GhostNGram.check_neverHalts c3900M c3900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3900t_closed)⟩
noncomputable def c3901M : Machine 4 := unpackMachine4 142575477
noncomputable def c3901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333403103c70f130f0cfc00c3c30c0f3cfc
noncomputable def c3901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cff2ffcbc0ec3c83f230cbc3203cb3f2
noncomputable def c3901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3901tl c3901tr
noncomputable def c3901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3901t⟩
theorem c3901tl_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901tl.values = true := by
  decide +kernel
theorem c3901tr_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901tr.values = true := by
  decide +kernel
theorem c3901t_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3901tl c3901tr (by decide +kernel) c3901tl_closed c3901tr_closed
noncomputable def c3901 : VerifiedNonhalting4 := ⟨c3901M,
  GhostNGram.check_neverHalts c3901M c3901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3901t_closed)⟩
noncomputable def c3902M : Machine 4 := unpackMachine4 142583477
noncomputable def c3902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c3902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033fcbff2f0383f2f0c80f2c3cb3f2
noncomputable def c3902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3902tl c3902tr
noncomputable def c3902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3902t⟩
theorem c3902tl_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902tl.values = true := by
  decide +kernel
theorem c3902tr_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902tr.values = true := by
  decide +kernel
theorem c3902t_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3902tl c3902tr (by decide +kernel) c3902tl_closed c3902tr_closed
noncomputable def c3902 : VerifiedNonhalting4 := ⟨c3902M,
  GhostNGram.check_neverHalts c3902M c3902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3902t_closed)⟩
noncomputable def c3903M : Machine 4 := unpackMachine4 142591477
noncomputable def c3903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1c3c4ccd33f3cfc00c3c3030f0031
noncomputable def c3903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f00ef038003cfc8ff203cb0f20fcbff2
noncomputable def c3903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3903tl c3903tr
noncomputable def c3903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3903t⟩
theorem c3903tl_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903tl.values = true := by
  decide +kernel
theorem c3903tr_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903tr.values = true := by
  decide +kernel
theorem c3903t_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3903tl c3903tr (by decide +kernel) c3903tl_closed c3903tr_closed
noncomputable def c3903 : VerifiedNonhalting4 := ⟨c3903M,
  GhostNGram.check_neverHalts c3903M c3903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3903t_closed)⟩
noncomputable def c3904M : Machine 4 := unpackMachine4 142615477
noncomputable def c3904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c7cfcfcf0cfc00c433cccf0c3c00c3c30f0f0f3c
noncomputable def c3904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b003cfc8ff2ffc8cf2f3c80f2f337c32c3c83f2
noncomputable def c3904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3904tl c3904tr
noncomputable def c3904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3904t⟩
theorem c3904tl_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904tl.values = true := by
  decide +kernel
theorem c3904tr_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904tr.values = true := by
  decide +kernel
theorem c3904t_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3904tl c3904tr (by decide +kernel) c3904tl_closed c3904tr_closed
noncomputable def c3904 : VerifiedNonhalting4 := ⟨c3904M,
  GhostNGram.check_neverHalts c3904M c3904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3904t_closed)⟩
noncomputable def c3905M : Machine 4 := unpackMachine4 142631477
noncomputable def c3905tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3f0f00cfc333f00c3c330f0000c33030fc0c0f0f0
noncomputable def c3905tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c3f330fcc00c7fff00ffc33ff03ffc3303c
noncomputable def c3905tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c3905tlll c3905tllr
noncomputable def c3905tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd3c33403cdc0f34c0cdc003400cdc0337c0cd
noncomputable def c3905tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcd33f37cfcd0ff340fcd0cf3733cd3cf370fcd
noncomputable def c3905tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c3905tlrl c3905tlrr
noncomputable def c3905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c3905tll c3905tlr
noncomputable def c3905trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccbc3320cccb333200ccb0332300cbc0323c0c8c332
noncomputable def c3905trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f23fcc8c0f2f03c83f32c3cc8cf32f3ccb3f32
noncomputable def c3905trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c3905trll c3905trlr
noncomputable def c3905trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0e03c3b0f0e33c38330e30fcbc3f23c03b330e
noncomputable def c3905trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfc330f0c0fc3c3f0c03c3cfc3bc0033030f03c3
noncomputable def c3905trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c3905trrl c3905trrr
noncomputable def c3905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c3905trl c3905trr
noncomputable def c3905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c3905tl c3905tr
noncomputable def c3905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c3905t⟩
theorem c3905tlll_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905tlll.values = true := by
  decide +kernel
theorem c3905tllr_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905tllr.values = true := by
  decide +kernel
theorem c3905tll_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c3905tlll c3905tllr (by decide +kernel) c3905tlll_closed c3905tllr_closed
theorem c3905tlrl_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905tlrl.values = true := by
  decide +kernel
theorem c3905tlrr_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905tlrr.values = true := by
  decide +kernel
theorem c3905tlr_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c3905tlrl c3905tlrr (by decide +kernel) c3905tlrl_closed c3905tlrr_closed
theorem c3905tl_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c3905tll c3905tlr (by decide +kernel) c3905tll_closed c3905tlr_closed
theorem c3905trll_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905trll.values = true := by
  decide +kernel
theorem c3905trlr_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905trlr.values = true := by
  decide +kernel
theorem c3905trl_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c3905trll c3905trlr (by decide +kernel) c3905trll_closed c3905trlr_closed
theorem c3905trrl_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905trrl.values = true := by
  decide +kernel
theorem c3905trrr_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905trrr.values = true := by
  decide +kernel
theorem c3905trr_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c3905trrl c3905trrr (by decide +kernel) c3905trrl_closed c3905trrr_closed
theorem c3905tr_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c3905trl c3905trr (by decide +kernel) c3905trl_closed c3905trr_closed
theorem c3905t_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c3905tl c3905tr (by decide +kernel) c3905tl_closed c3905tr_closed
noncomputable def c3905 : VerifiedNonhalting4 := ⟨c3905M,
  GhostNGram.check_neverHalts c3905M c3905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3905t_closed)⟩
noncomputable def c3906M : Machine 4 := unpackMachine4 142655477
noncomputable def c3906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403103c70f1f0f0cfc00c3c3030f3cfc
noncomputable def c3906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033fcbff2f0383f2f0c80f2c3cb3f2
noncomputable def c3906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3906tl c3906tr
noncomputable def c3906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3906t⟩
theorem c3906tl_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906tl.values = true := by
  decide +kernel
theorem c3906tr_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906tr.values = true := by
  decide +kernel
theorem c3906t_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3906tl c3906tr (by decide +kernel) c3906tl_closed c3906tr_closed
noncomputable def c3906 : VerifiedNonhalting4 := ⟨c3906M,
  GhostNGram.check_neverHalts c3906M c3906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3906t_closed)⟩
noncomputable def c3907M : Machine 4 := unpackMachine4 142671477
noncomputable def c3907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00c40f1c3c4cfc00c3c3030f3cfc
noncomputable def c3907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033fcbff2f0383f2f0c80f2c3cb3f2
noncomputable def c3907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3907tl c3907tr
noncomputable def c3907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3907t⟩
theorem c3907tl_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907tl.values = true := by
  decide +kernel
theorem c3907tr_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907tr.values = true := by
  decide +kernel
theorem c3907t_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3907tl c3907tr (by decide +kernel) c3907tl_closed c3907tr_closed
noncomputable def c3907 : VerifiedNonhalting4 := ⟨c3907M,
  GhostNGram.check_neverHalts c3907M c3907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3907t_closed)⟩
noncomputable def c3908M : Machine 4 := unpackMachine4 206575477
noncomputable def c3908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337cfc03c70f100f303c00c0c30f0c0cfc
noncomputable def c3908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cff2ffcbc0e30c83f23337ccd00cb3f2
noncomputable def c3908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3908tl c3908tr
noncomputable def c3908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3908t⟩
theorem c3908tl_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tl.values = true := by
  decide +kernel
theorem c3908tr_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tr.values = true := by
  decide +kernel
theorem c3908t_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3908tl c3908tr (by decide +kernel) c3908tl_closed c3908tr_closed
noncomputable def c3908 : VerifiedNonhalting4 := ⟨c3908M,
  GhostNGram.check_neverHalts c3908M c3908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3908t_closed)⟩
noncomputable def c3909M : Machine 4 := unpackMachine4 206583477
noncomputable def c3909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cfcf3f3c3000c0c3030f0031
noncomputable def c3909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b003cfc8ff2ffc80f2c3c80323337ccdf0c83f2
noncomputable def c3909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3909tl c3909tr
noncomputable def c3909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3909t⟩
theorem c3909tl_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909tl.values = true := by
  decide +kernel
theorem c3909tr_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909tr.values = true := by
  decide +kernel
theorem c3909t_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3909tl c3909tr (by decide +kernel) c3909tl_closed c3909tr_closed
noncomputable def c3909 : VerifiedNonhalting4 := ⟨c3909M,
  GhostNGram.check_neverHalts c3909M c3909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3909t_closed)⟩
noncomputable def c3910M : Machine 4 := unpackMachine4 206591477
noncomputable def c3910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337cfc00c0c3033f00f1
noncomputable def c3910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0e000fff20fcb3f23fc800e
noncomputable def c3910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3910tl c3910tr
noncomputable def c3910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3910t⟩
theorem c3910tl_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910tl.values = true := by
  decide +kernel
theorem c3910tr_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910tr.values = true := by
  decide +kernel
theorem c3910t_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3910tl c3910tr (by decide +kernel) c3910tl_closed c3910tr_closed
noncomputable def c3910 : VerifiedNonhalting4 := ⟨c3910M,
  GhostNGram.check_neverHalts c3910M c3910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3910t_closed)⟩
noncomputable def c3911M : Machine 4 := unpackMachine4 206623477
noncomputable def c3911tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf1ada769b8000f675a250f1a80769b83c6b675a6e331a800058c000000006018838000180aace00006000038003894
noncomputable def c3911tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcc6a01d9cb40004eceb1d3c5801db6863558003b1d0000000ca0400059d62818b10000ec740003aceb1d
noncomputable def c3911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038443047148) c3911tll c3911tlr
noncomputable def c3911trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2355800038201e33b4ed54078baceb658b100000e080788ed3b553c736759d14003da767458e623b3ad54078bad3b55
noncomputable def c3911trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c58000100c078baceada01e33b3ab6a3988003ada0000eb14e08078800060e01e23b6f2c80788eceada
noncomputable def c3911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c3911trl c3911trr
noncomputable def c3911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033725765) c3911tl c3911tr
noncomputable def c3911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daceb00769da6eb4c769cece759c3b380018000), (unpackWindows 9 3 5 0x1e39cc6b1cc40789e2c8d5716200038000), c3911t⟩
theorem c3911tll_closed : every (GhostNGram.checkLocal c3911M c3911S 2) c3911tll.values = true := by
  decide +kernel
theorem c3911tlr_closed : every (GhostNGram.checkLocal c3911M c3911S 2) c3911tlr.values = true := by
  decide +kernel
theorem c3911tl_closed : every (GhostNGram.checkLocal c3911M c3911S 2) c3911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038443047148) c3911tll c3911tlr (by decide +kernel) c3911tll_closed c3911tlr_closed
theorem c3911trl_closed : every (GhostNGram.checkLocal c3911M c3911S 2) c3911trl.values = true := by
  decide +kernel
theorem c3911trr_closed : every (GhostNGram.checkLocal c3911M c3911S 2) c3911trr.values = true := by
  decide +kernel
theorem c3911tr_closed : every (GhostNGram.checkLocal c3911M c3911S 2) c3911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c3911trl c3911trr (by decide +kernel) c3911trl_closed c3911trr_closed
theorem c3911t_closed : every (GhostNGram.checkLocal c3911M c3911S 2) c3911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033725765) c3911tl c3911tr (by decide +kernel) c3911tl_closed c3911tr_closed
noncomputable def c3911 : VerifiedNonhalting4 := ⟨c3911M,
  GhostNGram.check_neverHalts c3911M c3911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3911t_closed)⟩
noncomputable def c3912M : Machine 4 := unpackMachine4 206655477
noncomputable def c3912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7cfc03c70f130f3c3c00c0c30f0c0cfc
noncomputable def c3912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cff2ffcbc0ef0c83f233f7cfd00cb3f2
noncomputable def c3912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3912tl c3912tr
noncomputable def c3912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3912t⟩
theorem c3912tl_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912tl.values = true := by
  decide +kernel
theorem c3912tr_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912tr.values = true := by
  decide +kernel
theorem c3912t_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3912tl c3912tr (by decide +kernel) c3912tl_closed c3912tr_closed
noncomputable def c3912 : VerifiedNonhalting4 := ⟨c3912M,
  GhostNGram.check_neverHalts c3912M c3912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3912t_closed)⟩
noncomputable def c3913M : Machine 4 := unpackMachine4 206671477
noncomputable def c3913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc0ef038ff20fcb3f2ffcb0fdc3c40fdf3f003030c0cfc03c4032
noncomputable def c3913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3913t⟩
theorem c3913t_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913t.values = true := by
  decide +kernel
noncomputable def c3913 : VerifiedNonhalting4 := ⟨c3913M,
  GhostNGram.check_neverHalts c3913M c3913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3913t_closed)⟩
noncomputable def c3914M : Machine 4 := unpackMachine4 206711477
noncomputable def c3914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003ffcbc0ecfc80320fc8ff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c3914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3914t⟩
theorem c3914t_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914t.values = true := by
  decide +kernel
noncomputable def c3914 : VerifiedNonhalting4 := ⟨c3914M,
  GhostNGram.check_neverHalts c3914M c3914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3914t_closed)⟩
noncomputable def c3915M : Machine 4 := unpackMachine4 270567477
noncomputable def c3915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0033fcbff2f03b0f10fcbcfc00c0cfc03c73f2
noncomputable def c3915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3915t⟩
theorem c3915t_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915t.values = true := by
  decide +kernel
noncomputable def c3915 : VerifiedNonhalting4 := ⟨c3915M,
  GhostNGram.check_neverHalts c3915M c3915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3915t_closed)⟩
noncomputable def c3916M : Machine 4 := unpackMachine4 398575477
noncomputable def c3916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337cfc03c70f100f303c00c0c30f0c0cfc
noncomputable def c3916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033fcbff2f0383f23337ccd30cb3f2
noncomputable def c3916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3916tl c3916tr
noncomputable def c3916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3916t⟩
theorem c3916tl_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916tl.values = true := by
  decide +kernel
theorem c3916tr_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916tr.values = true := by
  decide +kernel
theorem c3916t_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3916tl c3916tr (by decide +kernel) c3916tl_closed c3916tr_closed
noncomputable def c3916 : VerifiedNonhalting4 := ⟨c3916M,
  GhostNGram.check_neverHalts c3916M c3916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3916t_closed)⟩
noncomputable def c3917M : Machine 4 := unpackMachine4 398583477
noncomputable def c3917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cfcf3f3c3000c0c3030f0031
noncomputable def c3917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00f3f23fcbff203cb0f23337ccdf0c83f2
noncomputable def c3917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3917tl c3917tr
noncomputable def c3917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3917t⟩
theorem c3917tl_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917tl.values = true := by
  decide +kernel
theorem c3917tr_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917tr.values = true := by
  decide +kernel
theorem c3917t_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3917tl c3917tr (by decide +kernel) c3917tl_closed c3917tr_closed
noncomputable def c3917 : VerifiedNonhalting4 := ⟨c3917M,
  GhostNGram.check_neverHalts c3917M c3917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3917t_closed)⟩
noncomputable def c3918M : Machine 4 := unpackMachine4 398615477
noncomputable def c3918tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f0333c3ccf3f33c3c0f3f03c000c0f030fc0c0033c
noncomputable def c3918tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000ff0f200fc8f00efc0c830f20c334f0cdfc334f0f2
noncomputable def c3918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3918tl c3918tr
noncomputable def c3918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3918t⟩
theorem c3918tl_closed : every (GhostNGram.checkLocal c3918M c3918S 2) c3918tl.values = true := by
  decide +kernel
theorem c3918tr_closed : every (GhostNGram.checkLocal c3918M c3918S 2) c3918tr.values = true := by
  decide +kernel
theorem c3918t_closed : every (GhostNGram.checkLocal c3918M c3918S 2) c3918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3918tl c3918tr (by decide +kernel) c3918tl_closed c3918tr_closed
noncomputable def c3918 : VerifiedNonhalting4 := ⟨c3918M,
  GhostNGram.check_neverHalts c3918M c3918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3918t_closed)⟩
noncomputable def c3919M : Machine 4 := unpackMachine4 398623477
noncomputable def c3919tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c3f3f03fcc3ff30fc3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c3919tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330d0fc3400f103034030d0f3f000310c0f03c3c0c3f00c31
noncomputable def c3919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c3919tll c3919tlr
noncomputable def c3919trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf200fc8fc323ccc8ff323cf34ffcd3c3343ccd3f334f032
noncomputable def c3919trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3c3f3f0fcf03f030fccc3f000fcc033f038f30e3fc3bc303
noncomputable def c3919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c3919trl c3919trr
noncomputable def c3919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c3919tl c3919tr
noncomputable def c3919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3919t⟩
theorem c3919tll_closed : every (GhostNGram.checkLocal c3919M c3919S 2) c3919tll.values = true := by
  decide +kernel
theorem c3919tlr_closed : every (GhostNGram.checkLocal c3919M c3919S 2) c3919tlr.values = true := by
  decide +kernel
theorem c3919tl_closed : every (GhostNGram.checkLocal c3919M c3919S 2) c3919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c3919tll c3919tlr (by decide +kernel) c3919tll_closed c3919tlr_closed
theorem c3919trl_closed : every (GhostNGram.checkLocal c3919M c3919S 2) c3919trl.values = true := by
  decide +kernel
theorem c3919trr_closed : every (GhostNGram.checkLocal c3919M c3919S 2) c3919trr.values = true := by
  decide +kernel
theorem c3919tr_closed : every (GhostNGram.checkLocal c3919M c3919S 2) c3919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c3919trl c3919trr (by decide +kernel) c3919trl_closed c3919trr_closed
theorem c3919t_closed : every (GhostNGram.checkLocal c3919M c3919S 2) c3919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c3919tl c3919tr (by decide +kernel) c3919tl_closed c3919tr_closed
noncomputable def c3919 : VerifiedNonhalting4 := ⟨c3919M,
  GhostNGram.check_neverHalts c3919M c3919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3919t_closed)⟩
noncomputable def c3920M : Machine 4 := unpackMachine4 398631477
noncomputable def c3920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0f3f000f1033c4f330000c0f03000cc030fc
noncomputable def c3920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc30030fc0c30330cf30e00fc8f00e00c3bc003
noncomputable def c3920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c3920tl c3920tr
noncomputable def c3920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c3920t⟩
theorem c3920tl_closed : every (GhostNGram.checkLocal c3920M c3920S 2) c3920tl.values = true := by
  decide +kernel
theorem c3920tr_closed : every (GhostNGram.checkLocal c3920M c3920S 2) c3920tr.values = true := by
  decide +kernel
theorem c3920t_closed : every (GhostNGram.checkLocal c3920M c3920S 2) c3920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c3920tl c3920tr (by decide +kernel) c3920tl_closed c3920tr_closed
noncomputable def c3920 : VerifiedNonhalting4 := ⟨c3920M,
  GhostNGram.check_neverHalts c3920M c3920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3920t_closed)⟩
noncomputable def c3921M : Machine 4 := unpackMachine4 398655477
noncomputable def c3921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b003f0c8cfdf3f43f203c7c3c33f3c3000c0c3030f00fd
noncomputable def c3921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3921t⟩
theorem c3921t_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921t.values = true := by
  decide +kernel
noncomputable def c3921 : VerifiedNonhalting4 := ⟨c3921M,
  GhostNGram.check_neverHalts c3921M c3921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3921t_closed)⟩
noncomputable def c3922M : Machine 4 := unpackMachine4 398671477
noncomputable def c3922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b003f3f43f230380f103f7c3000c0c3033f0cfd
noncomputable def c3922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3922t⟩
theorem c3922t_closed : every (GhostNGram.checkLocal c3922M c3922S 1) c3922t.values = true := by
  decide +kernel
noncomputable def c3922 : VerifiedNonhalting4 := ⟨c3922M,
  GhostNGram.check_neverHalts c3922M c3922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3922t_closed)⟩
noncomputable def c3923M : Machine 4 := unpackMachine4 1742567477
noncomputable def c3923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203c70f10fc8c3100c0cfcf3f3c31
noncomputable def c3923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff33b003003f0ceffcbc0e0338cce
noncomputable def c3923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3923tl c3923tr
noncomputable def c3923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3923t⟩
theorem c3923tl_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923tl.values = true := by
  decide +kernel
theorem c3923tr_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923tr.values = true := by
  decide +kernel
theorem c3923t_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3923tl c3923tr (by decide +kernel) c3923tl_closed c3923tr_closed
noncomputable def c3923 : VerifiedNonhalting4 := ⟨c3923M,
  GhostNGram.check_neverHalts c3923M c3923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3923t_closed)⟩
noncomputable def c3924M : Machine 4 := unpackMachine4 15822567477
noncomputable def c3924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203c70f10fc8c3100c0cfcf3f3c31
noncomputable def c3924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33b00300ff0ceffcbc0e0338cce
noncomputable def c3924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3924tl c3924tr
noncomputable def c3924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3924t⟩
theorem c3924tl_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tl.values = true := by
  decide +kernel
theorem c3924tr_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tr.values = true := by
  decide +kernel
theorem c3924t_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3924tl c3924tr (by decide +kernel) c3924tl_closed c3924tr_closed
noncomputable def c3924 : VerifiedNonhalting4 := ⟨c3924M,
  GhostNGram.check_neverHalts c3924M c3924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3924t_closed)⟩
noncomputable def c3925M : Machine 4 := unpackMachine4 22222567477
noncomputable def c3925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2f038ff1f3c43f1ffc7c3103c4ffc00c0cfc30c4cf1
noncomputable def c3925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fffcec00c3ce333bcce3f3803f
noncomputable def c3925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3925tl c3925tr
noncomputable def c3925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3925t⟩
theorem c3925tl_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925tl.values = true := by
  decide +kernel
theorem c3925tr_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925tr.values = true := by
  decide +kernel
theorem c3925t_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3925tl c3925tr (by decide +kernel) c3925tl_closed c3925tr_closed
noncomputable def c3925 : VerifiedNonhalting4 := ⟨c3925M,
  GhostNGram.check_neverHalts c3925M c3925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3925t_closed)⟩
noncomputable def c3926M : Machine 4 := unpackMachine4 526575477
noncomputable def c3926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c4cfc00c3c30c0f3cfc
noncomputable def c3926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fff2f03b3f230cbc320fc8ff2
noncomputable def c3926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3926tl c3926tr
noncomputable def c3926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3926t⟩
theorem c3926tl_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926tl.values = true := by
  decide +kernel
theorem c3926tr_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926tr.values = true := by
  decide +kernel
theorem c3926t_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3926tl c3926tr (by decide +kernel) c3926tl_closed c3926tr_closed
noncomputable def c3926 : VerifiedNonhalting4 := ⟨c3926M,
  GhostNGram.check_neverHalts c3926M c3926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3926t_closed)⟩
noncomputable def c3927M : Machine 4 := unpackMachine4 526583477
noncomputable def c3927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c3927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cff2ffcbc0ec3c83f230cbc3203cb3f2
noncomputable def c3927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3927tl c3927tr
noncomputable def c3927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3927t⟩
theorem c3927tl_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927tl.values = true := by
  decide +kernel
theorem c3927tr_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927tr.values = true := by
  decide +kernel
theorem c3927t_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3927tl c3927tr (by decide +kernel) c3927tl_closed c3927tr_closed
noncomputable def c3927 : VerifiedNonhalting4 := ⟨c3927M,
  GhostNGram.check_neverHalts c3927M c3927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3927t_closed)⟩
noncomputable def c3928M : Machine 4 := unpackMachine4 526591477
noncomputable def c3928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33403203370cd3337cfc03c7c3000c0c3033f30f1
noncomputable def c3928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00c00ec03bc0ecfc8ff230cbc320fcbff2
noncomputable def c3928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3928tl c3928tr
noncomputable def c3928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3928t⟩
theorem c3928tl_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928tl.values = true := by
  decide +kernel
theorem c3928tr_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928tr.values = true := by
  decide +kernel
theorem c3928t_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3928tl c3928tr (by decide +kernel) c3928tl_closed c3928tr_closed
noncomputable def c3928 : VerifiedNonhalting4 := ⟨c3928M,
  GhostNGram.check_neverHalts c3928M c3928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3928t_closed)⟩
noncomputable def c3929M : Machine 4 := unpackMachine4 526615477
noncomputable def c3929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3c33f033c00c3c30f0f0f3c
noncomputable def c3929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c3f2f038cf2f334c32f0cbcf2
noncomputable def c3929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3929tl c3929tr
noncomputable def c3929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3929t⟩
theorem c3929tl_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929tl.values = true := by
  decide +kernel
theorem c3929tr_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929tr.values = true := by
  decide +kernel
theorem c3929t_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3929tl c3929tr (by decide +kernel) c3929tl_closed c3929tr_closed
noncomputable def c3929 : VerifiedNonhalting4 := ⟨c3929M,
  GhostNGram.check_neverHalts c3929M c3929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3929t_closed)⟩
noncomputable def c3930M : Machine 4 := unpackMachine4 526623477
noncomputable def c3930tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c3930tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccd0cc343f0d3c33400f10c3f03cfc000c40c0d
noncomputable def c3930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c3930tll c3930tlr
noncomputable def c3930trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc0e003c803f23c038f3323ff34f0323f0c8ff32
noncomputable def c3930trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfc3f030fccc3f0f0fc3033fc3bc003f300fcf03
noncomputable def c3930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c3930trl c3930trr
noncomputable def c3930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c3930tl c3930tr
noncomputable def c3930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3930t⟩
theorem c3930tll_closed : every (GhostNGram.checkLocal c3930M c3930S 2) c3930tll.values = true := by
  decide +kernel
theorem c3930tlr_closed : every (GhostNGram.checkLocal c3930M c3930S 2) c3930tlr.values = true := by
  decide +kernel
theorem c3930tl_closed : every (GhostNGram.checkLocal c3930M c3930S 2) c3930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c3930tll c3930tlr (by decide +kernel) c3930tll_closed c3930tlr_closed
theorem c3930trl_closed : every (GhostNGram.checkLocal c3930M c3930S 2) c3930trl.values = true := by
  decide +kernel
theorem c3930trr_closed : every (GhostNGram.checkLocal c3930M c3930S 2) c3930trr.values = true := by
  decide +kernel
theorem c3930tr_closed : every (GhostNGram.checkLocal c3930M c3930S 2) c3930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c3930trl c3930trr (by decide +kernel) c3930trl_closed c3930trr_closed
theorem c3930t_closed : every (GhostNGram.checkLocal c3930M c3930S 2) c3930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c3930tl c3930tr (by decide +kernel) c3930tl_closed c3930tr_closed
noncomputable def c3930 : VerifiedNonhalting4 := ⟨c3930M,
  GhostNGram.check_neverHalts c3930M c3930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3930t_closed)⟩
noncomputable def c3931M : Machine 4 := unpackMachine4 526631477
noncomputable def c3931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3400f13c33433cd0cfc03ff0000c3f0303c3c030fc
noncomputable def c3931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0fc0033030c03c33c038330e0ccc80f3200fc80f0e
noncomputable def c3931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c3931tl c3931tr
noncomputable def c3931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3931t⟩
theorem c3931tl_closed : every (GhostNGram.checkLocal c3931M c3931S 2) c3931tl.values = true := by
  decide +kernel
theorem c3931tr_closed : every (GhostNGram.checkLocal c3931M c3931S 2) c3931tr.values = true := by
  decide +kernel
theorem c3931t_closed : every (GhostNGram.checkLocal c3931M c3931S 2) c3931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c3931tl c3931tr (by decide +kernel) c3931tl_closed c3931tr_closed
noncomputable def c3931 : VerifiedNonhalting4 := ⟨c3931M,
  GhostNGram.check_neverHalts c3931M c3931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3931t_closed)⟩
noncomputable def c3932M : Machine 4 := unpackMachine4 526655477
noncomputable def c3932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b00330cbc320fc80f133f7c3c00c3c3033f3cfd
noncomputable def c3932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3932t⟩
theorem c3932t_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932t.values = true := by
  decide +kernel
noncomputable def c3932 : VerifiedNonhalting4 := ⟨c3932M,
  GhostNGram.check_neverHalts c3932M c3932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3932t_closed)⟩
noncomputable def c3933M : Machine 4 := unpackMachine4 526671477
noncomputable def c3933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00cc32f0c83f203c4cfd00c3c3033f3cfd
noncomputable def c3933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3933t⟩
theorem c3933t_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933t.values = true := by
  decide +kernel
noncomputable def c3933 : VerifiedNonhalting4 := ⟨c3933M,
  GhostNGram.check_neverHalts c3933M c3933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3933t_closed)⟩
noncomputable def c3934M : Machine 4 := unpackMachine4 5710567477
noncomputable def c3934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f300fc03003fc0e000c0f100c0cfc0fcb003
noncomputable def c3934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3934t⟩
theorem c3934t_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934t.values = true := by
  decide +kernel
noncomputable def c3934 : VerifiedNonhalting4 := ⟨c3934M,
  GhostNGram.check_neverHalts c3934M c3934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3934t_closed)⟩
noncomputable def c3935M : Machine 4 := unpackMachine4 10830567477
noncomputable def c3935t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c0003f000cf00300fc8000e000c030fc003c4f00e
noncomputable def c3935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c3935t⟩
theorem c3935t_closed : every (GhostNGram.checkLocal c3935M c3935S 2) c3935t.values = true := by
  decide +kernel
noncomputable def c3935 : VerifiedNonhalting4 := ⟨c3935M,
  GhostNGram.check_neverHalts c3935M c3935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3935t_closed)⟩
noncomputable def c3936M : Machine 4 := unpackMachine4 12110567477
noncomputable def c3936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f300fc03003fc0e000c0f100c0cfc0fcb003
noncomputable def c3936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3936t⟩
theorem c3936t_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936t.values = true := by
  decide +kernel
noncomputable def c3936 : VerifiedNonhalting4 := ⟨c3936M,
  GhostNGram.check_neverHalts c3936M c3936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3936t_closed)⟩
noncomputable def c3937M : Machine 4 := unpackMachine4 15950567477
noncomputable def c3937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcb0f10fcb3f230c7c3100c0cfcf3f00f1
noncomputable def c3937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0300ff03ff33b003033b0ce3338c03
noncomputable def c3937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3937tl c3937tr
noncomputable def c3937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3937t⟩
theorem c3937tl_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937tl.values = true := by
  decide +kernel
theorem c3937tr_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937tr.values = true := by
  decide +kernel
theorem c3937t_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3937tl c3937tr (by decide +kernel) c3937tl_closed c3937tr_closed
noncomputable def c3937 : VerifiedNonhalting4 := ⟨c3937M,
  GhostNGram.check_neverHalts c3937M c3937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3937t_closed)⟩
noncomputable def c3938M : Machine 4 := unpackMachine4 18510567477
noncomputable def c3938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc03f00c03f0fcbc0e00c0cfc03c7003
noncomputable def c3938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3938t⟩
theorem c3938t_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938t.values = true := by
  decide +kernel
noncomputable def c3938 : VerifiedNonhalting4 := ⟨c3938M,
  GhostNGram.check_neverHalts c3938M c3938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3938t_closed)⟩
noncomputable def c3939M : Machine 4 := unpackMachine4 24910567477
noncomputable def c3939tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ef33bfce03c43f200c0cfc3ff3c0e
noncomputable def c3939tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3fc0c0c3c30f303300fc030c0cf03
noncomputable def c3939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c3939tll c3939tlr
noncomputable def c3939trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcc3ff0fc33fff0c03f0f0f3c33f0f03f
noncomputable def c3939trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfffcfc0ffc3ffcff
noncomputable def c3939tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3903) c3939trl c3939trr
noncomputable def c3939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c3939tl c3939tr
noncomputable def c3939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3939t⟩
theorem c3939tll_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939tll.values = true := by
  decide +kernel
theorem c3939tlr_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939tlr.values = true := by
  decide +kernel
theorem c3939tl_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c3939tll c3939tlr (by decide +kernel) c3939tll_closed c3939tlr_closed
theorem c3939trl_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939trl.values = true := by
  decide +kernel
theorem c3939trr_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939trr.values = true := by
  decide +kernel
theorem c3939tr_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3903) c3939trl c3939trr (by decide +kernel) c3939trl_closed c3939trr_closed
theorem c3939t_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c3939tl c3939tr (by decide +kernel) c3939tl_closed c3939tr_closed
noncomputable def c3939 : VerifiedNonhalting4 := ⟨c3939M,
  GhostNGram.check_neverHalts c3939M c3939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3939t_closed)⟩
noncomputable def c3940M : Machine 4 := unpackMachine4 718575477
noncomputable def c3940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337cfc03c70f100f303c00c0c30f0c0cfc
noncomputable def c3940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333fcbff2f0383f23337ccd30cb3f2
noncomputable def c3940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3940tl c3940tr
noncomputable def c3940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3940t⟩
theorem c3940tl_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940tl.values = true := by
  decide +kernel
theorem c3940tr_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940tr.values = true := by
  decide +kernel
theorem c3940t_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3940tl c3940tr (by decide +kernel) c3940tl_closed c3940tr_closed
noncomputable def c3940 : VerifiedNonhalting4 := ⟨c3940M,
  GhostNGram.check_neverHalts c3940M c3940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3940t_closed)⟩
noncomputable def c3941M : Machine 4 := unpackMachine4 718583477
noncomputable def c3941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cfcf3f3c3000c0c3030f0031
noncomputable def c3941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cf3f23fcbff203cb0f23337ccdf0c83f2
noncomputable def c3941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3941tl c3941tr
noncomputable def c3941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3941t⟩
theorem c3941tl_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tl.values = true := by
  decide +kernel
theorem c3941tr_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tr.values = true := by
  decide +kernel
theorem c3941t_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3941tl c3941tr (by decide +kernel) c3941tl_closed c3941tr_closed
noncomputable def c3941 : VerifiedNonhalting4 := ⟨c3941M,
  GhostNGram.check_neverHalts c3941M c3941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3941t_closed)⟩
noncomputable def c3942M : Machine 4 := unpackMachine4 718591477
noncomputable def c3942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0e00cfff2cfc8ff2003b0cdc3c40cdf3f003030c0cfc03c43f2
noncomputable def c3942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3942t⟩
theorem c3942t_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942t.values = true := by
  decide +kernel
noncomputable def c3942 : VerifiedNonhalting4 := ⟨c3942M,
  GhostNGram.check_neverHalts c3942M c3942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3942t_closed)⟩
noncomputable def c3943M : Machine 4 := unpackMachine4 718615477
noncomputable def c3943tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf0f03cfc0f0033c3ccc3f330000c33030fc0c3303c
noncomputable def c3943tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd003c7c0cd3c33430fccccf0f33cfccf03cfc
noncomputable def c3943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c3943tll c3943tlr
noncomputable def c3943trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f20c3cb30f23c3c8f032cf334fccdff337f032
noncomputable def c3943trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf33cc3bc033f03cc03f2cf3c8fcf2ff3c8f00e
noncomputable def c3943tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c3943trl c3943trr
noncomputable def c3943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c3943tl c3943tr
noncomputable def c3943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c3943t⟩
theorem c3943tll_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943tll.values = true := by
  decide +kernel
theorem c3943tlr_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943tlr.values = true := by
  decide +kernel
theorem c3943tl_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c3943tll c3943tlr (by decide +kernel) c3943tll_closed c3943tlr_closed
theorem c3943trl_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943trl.values = true := by
  decide +kernel
theorem c3943trr_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943trr.values = true := by
  decide +kernel
theorem c3943tr_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c3943trl c3943trr (by decide +kernel) c3943trl_closed c3943trr_closed
theorem c3943t_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c3943tl c3943tr (by decide +kernel) c3943tl_closed c3943tr_closed
noncomputable def c3943 : VerifiedNonhalting4 := ⟨c3943M,
  GhostNGram.check_neverHalts c3943M c3943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3943t_closed)⟩
noncomputable def c3944M : Machine 4 := unpackMachine4 718631477
noncomputable def c3944tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333323cf3433320cf34c0cdf033733cd003c430fccc3f0f0f0000c33030fc3c300f1
noncomputable def c3944tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f300fcf03f3cfc3bcf0e0fc3bc033c3c38f00e03c38c3f200fcb03f2f0fc8cf0e
noncomputable def c3944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c3944tl c3944tr
noncomputable def c3944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c3944t⟩
theorem c3944tl_closed : every (GhostNGram.checkLocal c3944M c3944S 2) c3944tl.values = true := by
  decide +kernel
theorem c3944tr_closed : every (GhostNGram.checkLocal c3944M c3944S 2) c3944tr.values = true := by
  decide +kernel
theorem c3944t_closed : every (GhostNGram.checkLocal c3944M c3944S 2) c3944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c3944tl c3944tr (by decide +kernel) c3944tl_closed c3944tr_closed
noncomputable def c3944 : VerifiedNonhalting4 := ⟨c3944M,
  GhostNGram.check_neverHalts c3944M c3944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3944t_closed)⟩
noncomputable def c3945M : Machine 4 := unpackMachine4 718655477
noncomputable def c3945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7cfc03c70f130f3c3c00c0c30f0c0cfc
noncomputable def c3945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333fcbff2f0383f233f7cfdf0cb3f2
noncomputable def c3945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3945tl c3945tr
noncomputable def c3945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3945t⟩
theorem c3945tl_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945tl.values = true := by
  decide +kernel
theorem c3945tr_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945tr.values = true := by
  decide +kernel
theorem c3945t_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3945tl c3945tr (by decide +kernel) c3945tl_closed c3945tr_closed
noncomputable def c3945 : VerifiedNonhalting4 := ⟨c3945M,
  GhostNGram.check_neverHalts c3945M c3945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3945t_closed)⟩
noncomputable def c3946M : Machine 4 := unpackMachine4 718671477
noncomputable def c3946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033303bc0e3fc83f2cfcbff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c3946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3946t⟩
theorem c3946t_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946t.values = true := by
  decide +kernel
noncomputable def c3946 : VerifiedNonhalting4 := ⟨c3946M,
  GhostNGram.check_neverHalts c3946M c3946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3946t_closed)⟩
noncomputable def c3947M : Machine 4 := unpackMachine4 718711477
noncomputable def c3947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b0333fc83f2cfcbff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c3947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3947t⟩
theorem c3947t_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947t.values = true := by
  decide +kernel
noncomputable def c3947 : VerifiedNonhalting4 := ⟨c3947M,
  GhostNGram.check_neverHalts c3947M c3947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3947t_closed)⟩
noncomputable def c3948M : Machine 4 := unpackMachine4 718719477
noncomputable def c3948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c3948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0333fcbff2f0383f3
noncomputable def c3948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3948tl c3948tr
noncomputable def c3948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3948t⟩
theorem c3948tl_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948tl.values = true := by
  decide +kernel
theorem c3948tr_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948tr.values = true := by
  decide +kernel
theorem c3948t_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3948tl c3948tr (by decide +kernel) c3948tl_closed c3948tr_closed
noncomputable def c3948 : VerifiedNonhalting4 := ⟨c3948M,
  GhostNGram.check_neverHalts c3948M c3948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3948t_closed)⟩
noncomputable def c3949M : Machine 4 := unpackMachine4 2062567477
noncomputable def c3949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc33b033f038ff2ffc80ce0fc80f1c3c7cfc00c0cfc30c73f2
noncomputable def c3949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3949t⟩
theorem c3949t_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949t.values = true := by
  decide +kernel
noncomputable def c3949 : VerifiedNonhalting4 := ⟨c3949M,
  GhostNGram.check_neverHalts c3949M c3949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3949t_closed)⟩
noncomputable def c3950M : Machine 4 := unpackMachine4 5902567477
noncomputable def c3950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0cc0ceffcbc0ec33b3f2c3c43f230c403033f3cfc03c4ff2
noncomputable def c3950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3950t⟩
theorem c3950t_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950t.values = true := by
  decide +kernel
noncomputable def c3950 : VerifiedNonhalting4 := ⟨c3950M,
  GhostNGram.check_neverHalts c3950M c3950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3950t_closed)⟩
noncomputable def c3951M : Machine 4 := unpackMachine4 12302567477
noncomputable def c3951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0cc0ceffcbc0ec33b3f2c3c43f230c403033f3cfc03c4ff2
noncomputable def c3951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3951t⟩
theorem c3951t_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951t.values = true := by
  decide +kernel
noncomputable def c3951 : VerifiedNonhalting4 := ⟨c3951M,
  GhostNGram.check_neverHalts c3951M c3951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3951t_closed)⟩
noncomputable def c3952M : Machine 4 := unpackMachine4 16142567477
noncomputable def c3952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33b033f038ff2ffc80ce0fc80f1c3c7cfc00c0cfc30c73f2
noncomputable def c3952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3952t⟩
theorem c3952t_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952t.values = true := by
  decide +kernel
noncomputable def c3952 : VerifiedNonhalting4 := ⟨c3952M,
  GhostNGram.check_neverHalts c3952M c3952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3952t_closed)⟩
noncomputable def c3953M : Machine 4 := unpackMachine4 18702567477
noncomputable def c3953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f230c7c3100c0cfcf3f00f1
noncomputable def c3953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc0ccc3300fcccef0380cec33bcce
noncomputable def c3953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3953tl c3953tr
noncomputable def c3953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3953t⟩
theorem c3953tl_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953tl.values = true := by
  decide +kernel
theorem c3953tr_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953tr.values = true := by
  decide +kernel
theorem c3953t_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3953tl c3953tr (by decide +kernel) c3953tl_closed c3953tr_closed
noncomputable def c3953 : VerifiedNonhalting4 := ⟨c3953M,
  GhostNGram.check_neverHalts c3953M c3953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3953t_closed)⟩
noncomputable def c3954M : Machine 4 := unpackMachine4 22542567477
noncomputable def c3954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33b033f038ff2ffc80ce0fc80f1c3c7cfc00c0cfc30c73f2
noncomputable def c3954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3954t⟩
theorem c3954t_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954t.values = true := by
  decide +kernel
noncomputable def c3954 : VerifiedNonhalting4 := ⟨c3954M,
  GhostNGram.check_neverHalts c3954M c3954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3954t_closed)⟩
noncomputable def c3955M : Machine 4 := unpackMachine4 846575477
noncomputable def c3955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfff2f03b3f230c83f23fc8ccd03c70f133f0030f0c303cf3f3ccd
noncomputable def c3955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3955t⟩
theorem c3955t_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955t.values = true := by
  decide +kernel
noncomputable def c3955 : VerifiedNonhalting4 := ⟨c3955M,
  GhostNGram.check_neverHalts c3955M c3955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3955t_closed)⟩
noncomputable def c3956M : Machine 4 := unpackMachine4 846583477
noncomputable def c3956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c3956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccff2ffcbc0ec3c83f230cbc3203cb3f2
noncomputable def c3956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3956tl c3956tr
noncomputable def c3956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3956t⟩
theorem c3956tl_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tl.values = true := by
  decide +kernel
theorem c3956tr_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tr.values = true := by
  decide +kernel
theorem c3956t_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3956tl c3956tr (by decide +kernel) c3956tl_closed c3956tr_closed
noncomputable def c3956 : VerifiedNonhalting4 := ⟨c3956M,
  GhostNGram.check_neverHalts c3956M c3956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3956t_closed)⟩
noncomputable def c3957M : Machine 4 := unpackMachine4 846591477
noncomputable def c3957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337cfc00c3c3033f00f1
noncomputable def c3957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0e00cfff20fcb3f23fcb00e
noncomputable def c3957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3957tl c3957tr
noncomputable def c3957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3957t⟩
theorem c3957tl_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957tl.values = true := by
  decide +kernel
theorem c3957tr_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957tr.values = true := by
  decide +kernel
theorem c3957t_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3957tl c3957tr (by decide +kernel) c3957tl_closed c3957tr_closed
noncomputable def c3957 : VerifiedNonhalting4 := ⟨c3957M,
  GhostNGram.check_neverHalts c3957M c3957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3957t_closed)⟩
noncomputable def c3958M : Machine 4 := unpackMachine4 846615477
noncomputable def c3958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7f3c33f3cfc0cf333c00c3c30f0f0f3c
noncomputable def c3958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cf3f23fcbff233cbcf2f334c32f0c83f2
noncomputable def c3958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3958tl c3958tr
noncomputable def c3958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3958t⟩
theorem c3958tl_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tl.values = true := by
  decide +kernel
theorem c3958tr_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tr.values = true := by
  decide +kernel
theorem c3958t_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3958tl c3958tr (by decide +kernel) c3958tl_closed c3958tr_closed
noncomputable def c3958 : VerifiedNonhalting4 := ⟨c3958M,
  GhostNGram.check_neverHalts c3958M c3958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3958t_closed)⟩
noncomputable def c3959M : Machine 4 := unpackMachine4 846631477
noncomputable def c3959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8ccdf334c32f3f00f100c3c3033f30f1
noncomputable def c3959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cc0f30c3b30effc8c0ef038f0e
noncomputable def c3959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3959tl c3959tr
noncomputable def c3959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3959t⟩
theorem c3959tl_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959tl.values = true := by
  decide +kernel
theorem c3959tr_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959tr.values = true := by
  decide +kernel
theorem c3959t_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3959tl c3959tr (by decide +kernel) c3959tl_closed c3959tr_closed
noncomputable def c3959 : VerifiedNonhalting4 := ⟨c3959M,
  GhostNGram.check_neverHalts c3959M c3959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3959t_closed)⟩
noncomputable def c3960M : Machine 4 := unpackMachine4 846655477
noncomputable def c3960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c3960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfff2f03b3f230cbc320fc8ff2
noncomputable def c3960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3960tl c3960tr
noncomputable def c3960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3960t⟩
theorem c3960tl_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960tl.values = true := by
  decide +kernel
theorem c3960tr_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960tr.values = true := by
  decide +kernel
theorem c3960t_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3960tl c3960tr (by decide +kernel) c3960tl_closed c3960tr_closed
noncomputable def c3960 : VerifiedNonhalting4 := ⟨c3960M,
  GhostNGram.check_neverHalts c3960M c3960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3960t_closed)⟩
noncomputable def c3961M : Machine 4 := unpackMachine4 846671477
noncomputable def c3961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033ffcbc0ecfc8c320fc8ff233f40f1c3c4cfc00c3c30f3f3cfd
noncomputable def c3961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3961t⟩
theorem c3961t_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961t.values = true := by
  decide +kernel
noncomputable def c3961 : VerifiedNonhalting4 := ⟨c3961M,
  GhostNGram.check_neverHalts c3961M c3961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3961t_closed)⟩
noncomputable def c3962M : Machine 4 := unpackMachine4 910567477
noncomputable def c3962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cfc0e3fcbff2c0cf0f10fcbcfc00c0cfc03c73f2
noncomputable def c3962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3962t⟩
theorem c3962t_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962t.values = true := by
  decide +kernel
noncomputable def c3962 : VerifiedNonhalting4 := ⟨c3962M,
  GhostNGram.check_neverHalts c3962M c3962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3962t_closed)⟩
noncomputable def c3963M : Machine 4 := unpackMachine4 1038575477
noncomputable def c3963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37cfc03c70f103f30fc00c0cf0f3c0cfc
noncomputable def c3963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ffc8c0ef03b3f23f37fcd0fc8ff2
noncomputable def c3963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c3963tl c3963tr
noncomputable def c3963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3963t⟩
theorem c3963tl_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963tl.values = true := by
  decide +kernel
theorem c3963tr_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963tr.values = true := by
  decide +kernel
theorem c3963t_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c3963tl c3963tr (by decide +kernel) c3963tl_closed c3963tr_closed
noncomputable def c3963 : VerifiedNonhalting4 := ⟨c3963M,
  GhostNGram.check_neverHalts c3963M c3963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3963t_closed)⟩
noncomputable def c3964M : Machine 4 := unpackMachine4 1038583477
noncomputable def c3964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd00340f1c3c700df3f0c3c33f0cf000c3c30f3c0031
noncomputable def c3964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b0333fc83f2cfcbff203cbfcdf0cb3cdf3343cd3f370f2
noncomputable def c3964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3964tl c3964tr
noncomputable def c3964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3964t⟩
theorem c3964tl_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964tl.values = true := by
  decide +kernel
theorem c3964tr_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964tr.values = true := by
  decide +kernel
theorem c3964t_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3964tl c3964tr (by decide +kernel) c3964tl_closed c3964tr_closed
noncomputable def c3964 : VerifiedNonhalting4 := ⟨c3964M,
  GhostNGram.check_neverHalts c3964M c3964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3964t_closed)⟩
noncomputable def c3965M : Machine 4 := unpackMachine4 1038615477
noncomputable def c3965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f3ff3c0c3f0f0fc03cf03f3c000c0f0f0fc3c0ff3c
noncomputable def c3965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cff3f23c03bf00e00fc833f20cf34f3cdfcf34f3f2
noncomputable def c3965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3965tl c3965tr
noncomputable def c3965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3965t⟩
theorem c3965tl_closed : every (GhostNGram.checkLocal c3965M c3965S 2) c3965tl.values = true := by
  decide +kernel
theorem c3965tr_closed : every (GhostNGram.checkLocal c3965M c3965S 2) c3965tr.values = true := by
  decide +kernel
theorem c3965t_closed : every (GhostNGram.checkLocal c3965M c3965S 2) c3965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3965tl c3965tr (by decide +kernel) c3965tl_closed c3965tr_closed
noncomputable def c3965 : VerifiedNonhalting4 := ⟨c3965M,
  GhostNGram.check_neverHalts c3965M c3965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3965t_closed)⟩
noncomputable def c3966M : Machine 4 := unpackMachine4 1038623477
noncomputable def c3966tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc0fff03f3c3fcf03cfc3ff303c3c3fc30000c3f030fccc3f0f0
noncomputable def c3966tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0d0fc3400f103034330d0f3f000310c0f03c3c0c3f00c31
noncomputable def c3966tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c3966tll c3966tlr
noncomputable def c3966trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf200fc8fc323ccc8ff320ff34ffcd3f33433cd3cf34f032
noncomputable def c3966trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f3f3fcfcf33f03cfccf3f00cfcc333f038f30e3fc3bc333
noncomputable def c3966tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c3966trl c3966trr
noncomputable def c3966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c3966tl c3966tr
noncomputable def c3966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3966t⟩
theorem c3966tll_closed : every (GhostNGram.checkLocal c3966M c3966S 2) c3966tll.values = true := by
  decide +kernel
theorem c3966tlr_closed : every (GhostNGram.checkLocal c3966M c3966S 2) c3966tlr.values = true := by
  decide +kernel
theorem c3966tl_closed : every (GhostNGram.checkLocal c3966M c3966S 2) c3966tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c3966tll c3966tlr (by decide +kernel) c3966tll_closed c3966tlr_closed
theorem c3966trl_closed : every (GhostNGram.checkLocal c3966M c3966S 2) c3966trl.values = true := by
  decide +kernel
theorem c3966trr_closed : every (GhostNGram.checkLocal c3966M c3966S 2) c3966trr.values = true := by
  decide +kernel
theorem c3966tr_closed : every (GhostNGram.checkLocal c3966M c3966S 2) c3966tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c3966trl c3966trr (by decide +kernel) c3966trl_closed c3966trr_closed
theorem c3966t_closed : every (GhostNGram.checkLocal c3966M c3966S 2) c3966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c3966tl c3966tr (by decide +kernel) c3966tl_closed c3966tr_closed
noncomputable def c3966 : VerifiedNonhalting4 := ⟨c3966M,
  GhostNGram.check_neverHalts c3966M c3966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3966t_closed)⟩
noncomputable def c3967M : Machine 4 := unpackMachine4 1038655477
noncomputable def c3967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b0333ff7ffd0fcbcfc03c7cf000c0cf033f03fd
noncomputable def c3967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3967t⟩
theorem c3967t_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967t.values = true := by
  decide +kernel
noncomputable def c3967 : VerifiedNonhalting4 := ⟨c3967M,
  GhostNGram.check_neverHalts c3967M c3967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3967t_closed)⟩
noncomputable def c3968M : Machine 4 := unpackMachine4 4942567477
noncomputable def c3968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf10fcb3f203c70f100c0cfcf3f0cf1
noncomputable def c3968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c033c0cc0cfcf38fce003bc0e0f3bfce
noncomputable def c3968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3968tl c3968tr
noncomputable def c3968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3968t⟩
theorem c3968tl_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tl.values = true := by
  decide +kernel
theorem c3968tr_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tr.values = true := by
  decide +kernel
theorem c3968t_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3968tl c3968tr (by decide +kernel) c3968tl_closed c3968tr_closed
noncomputable def c3968 : VerifiedNonhalting4 := ⟨c3968M,
  GhostNGram.check_neverHalts c3968M c3968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3968t_closed)⟩
noncomputable def c3969M : Machine 4 := unpackMachine4 6222567477
noncomputable def c3969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf10fcb3f203c70f100c0cfcf3f0cf1
noncomputable def c3969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f033003c0cf3f3bfcef0383cecf38033
noncomputable def c3969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3969tl c3969tr
noncomputable def c3969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3969t⟩
theorem c3969tl_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969tl.values = true := by
  decide +kernel
theorem c3969tr_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969tr.values = true := by
  decide +kernel
theorem c3969t_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3969tl c3969tr (by decide +kernel) c3969tl_closed c3969tr_closed
noncomputable def c3969 : VerifiedNonhalting4 := ⟨c3969M,
  GhostNGram.check_neverHalts c3969M c3969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3969t_closed)⟩
noncomputable def c3970M : Machine 4 := unpackMachine4 17742567477
noncomputable def c3970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf10fcb3f203c70f100c0cfcf3f0cf1
noncomputable def c3970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff3b03303ff3ce303bc0e0f38fce
noncomputable def c3970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3970tl c3970tr
noncomputable def c3970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3970t⟩
theorem c3970tl_closed : every (GhostNGram.checkLocal c3970M c3970S 1) c3970tl.values = true := by
  decide +kernel
theorem c3970tr_closed : every (GhostNGram.checkLocal c3970M c3970S 1) c3970tr.values = true := by
  decide +kernel
theorem c3970t_closed : every (GhostNGram.checkLocal c3970M c3970S 1) c3970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3970tl c3970tr (by decide +kernel) c3970tl_closed c3970tr_closed
noncomputable def c3970 : VerifiedNonhalting4 := ⟨c3970M,
  GhostNGram.check_neverHalts c3970M c3970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3970t_closed)⟩
noncomputable def c3971M : Machine 4 := unpackMachine4 22862567477
noncomputable def c3971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83f13fc7ff103c4cf100c0cfc3ff3cf1
noncomputable def c3971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffff3b033f3383ce3f3b03f
noncomputable def c3971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3971tl c3971tr
noncomputable def c3971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3971t⟩
theorem c3971tl_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971tl.values = true := by
  decide +kernel
theorem c3971tr_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971tr.values = true := by
  decide +kernel
theorem c3971t_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3971tl c3971tr (by decide +kernel) c3971tl_closed c3971tr_closed
noncomputable def c3971 : VerifiedNonhalting4 := ⟨c3971M,
  GhostNGram.check_neverHalts c3971M c3971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3971t_closed)⟩
noncomputable def c3972M : Machine 4 := unpackMachine4 24142567477
noncomputable def c3972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fcfcef0383ceff38ff2f3c43f203c403033f3cfc33c7ff2
noncomputable def c3972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3972t⟩
theorem c3972t_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972t.values = true := by
  decide +kernel
noncomputable def c3972 : VerifiedNonhalting4 := ⟨c3972M,
  GhostNGram.check_neverHalts c3972M c3972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3972t_closed)⟩
noncomputable def c3973M : Machine 4 := unpackMachine4 1166575477
noncomputable def c3973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1c3c4ccdf0f0cfc00c3c30c0f3cfc
noncomputable def c3973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333fcbff2f0383f2f0c8cf2f3cb3f2
noncomputable def c3973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3973tl c3973tr
noncomputable def c3973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3973t⟩
theorem c3973tl_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973tl.values = true := by
  decide +kernel
theorem c3973tr_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973tr.values = true := by
  decide +kernel
theorem c3973t_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3973tl c3973tr (by decide +kernel) c3973tl_closed c3973tr_closed
noncomputable def c3973 : VerifiedNonhalting4 := ⟨c3973M,
  GhostNGram.check_neverHalts c3973M c3973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3973t_closed)⟩
noncomputable def c3974M : Machine 4 := unpackMachine4 1166583477
noncomputable def c3974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d333403103c70f1f0f0cfc00c3c3030f3cfc
noncomputable def c3974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cf3f23fcbff233cbcf2f0c80f2c3c83f2
noncomputable def c3974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3974tl c3974tr
noncomputable def c3974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3974t⟩
theorem c3974tl_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974tl.values = true := by
  decide +kernel
theorem c3974tr_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974tr.values = true := by
  decide +kernel
theorem c3974t_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3974tl c3974tr (by decide +kernel) c3974tl_closed c3974tr_closed
noncomputable def c3974 : VerifiedNonhalting4 := ⟨c3974M,
  GhostNGram.check_neverHalts c3974M c3974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3974t_closed)⟩
noncomputable def c3975M : Machine 4 := unpackMachine4 1166591477
noncomputable def c3975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdf0c80f1c3c4ccdf0f0cfc00c3c3030f3cfc
noncomputable def c3975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cfff2c03bc0e0fcb3f2c3c8cf2f3c8ff2
noncomputable def c3975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3975tl c3975tr
noncomputable def c3975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3975t⟩
theorem c3975tl_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975tl.values = true := by
  decide +kernel
theorem c3975tr_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975tr.values = true := by
  decide +kernel
theorem c3975t_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3975tl c3975tr (by decide +kernel) c3975tl_closed c3975tr_closed
noncomputable def c3975 : VerifiedNonhalting4 := ⟨c3975M,
  GhostNGram.check_neverHalts c3975M c3975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3975t_closed)⟩
noncomputable def c3976M : Machine 4 := unpackMachine4 1166615477
noncomputable def c3976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc3f2f038cf2f337c32f3c80f1fcf0cfc0cf0030f0c3c3c3cf0ccd
noncomputable def c3976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3976t⟩
theorem c3976t_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976t.values = true := by
  decide +kernel
noncomputable def c3976 : VerifiedNonhalting4 := ⟨c3976M,
  GhostNGram.check_neverHalts c3976M c3976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3976t_closed)⟩
noncomputable def c3977M : Machine 4 := unpackMachine4 1166623477
noncomputable def c3977tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11a32874003d19463d7df2000e874000000328100014650a04000328ca1d3be746522c0efb8000ca43be601d22c0003800379400000000602f938000180000f4651e50ef9d2348b0
noncomputable def c3977tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1df1a32748ef5000048301de3a32748077800050e01de0026ea8077b28c9d200000194e08efb80746657df20000e08077c691a4d01de3a46934077b291a4d01de3a329740003285382
noncomputable def c3977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025721917) c3977tl c3977tr
noncomputable def c3977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x148d28ca00748d22ca44748c68c65183a300018000), (unpackWindows 5 3 5 0x3ef93bee03bc0038000), c3977t⟩
theorem c3977tl_closed : every (GhostNGram.checkLocal c3977M c3977S 2) c3977tl.values = true := by
  decide +kernel
theorem c3977tr_closed : every (GhostNGram.checkLocal c3977M c3977S 2) c3977tr.values = true := by
  decide +kernel
theorem c3977t_closed : every (GhostNGram.checkLocal c3977M c3977S 2) c3977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025721917) c3977tl c3977tr (by decide +kernel) c3977tl_closed c3977tr_closed
noncomputable def c3977 : VerifiedNonhalting4 := ⟨c3977M,
  GhostNGram.check_neverHalts c3977M c3977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3977t_closed)⟩
noncomputable def c3978M : Machine 4 := unpackMachine4 1166631477
noncomputable def c3978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8ccdf337c3233f3cfc00c3c30f0f00f1
noncomputable def c3978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cc0f3f03830e0fc8ff2ffc8f0e
noncomputable def c3978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3978tl c3978tr
noncomputable def c3978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3978t⟩
theorem c3978tl_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978tl.values = true := by
  decide +kernel
theorem c3978tr_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978tr.values = true := by
  decide +kernel
theorem c3978t_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3978tl c3978tr (by decide +kernel) c3978tl_closed c3978tr_closed
noncomputable def c3978 : VerifiedNonhalting4 := ⟨c3978M,
  GhostNGram.check_neverHalts c3978M c3978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3978t_closed)⟩
noncomputable def c3979M : Machine 4 := unpackMachine4 1166655477
noncomputable def c3979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0cfcf2f0c8cf20fc80f133f7c3c00c3c3033f3cfd
noncomputable def c3979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3979t⟩
theorem c3979t_closed : every (GhostNGram.checkLocal c3979M c3979S 1) c3979t.values = true := by
  decide +kernel
noncomputable def c3979 : VerifiedNonhalting4 := ⟨c3979M,
  GhostNGram.check_neverHalts c3979M c3979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3979t_closed)⟩
noncomputable def c3980M : Machine 4 := unpackMachine4 1166671477
noncomputable def c3980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0cfcf2f0c8cf20fc80f133f7c3c00c3c3033f3cfd
noncomputable def c3980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3980t⟩
theorem c3980t_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980t.values = true := by
  decide +kernel
noncomputable def c3980 : VerifiedNonhalting4 := ⟨c3980M,
  GhostNGram.check_neverHalts c3980M c3980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3980t_closed)⟩
noncomputable def c3981M : Machine 4 := unpackMachine4 2510567477
noncomputable def c3981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f233f3cfc00c00fcc3f00f1
noncomputable def c3981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf3303bc0ec0cfcf3
noncomputable def c3981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3981tl c3981tr
noncomputable def c3981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3981t⟩
theorem c3981tl_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981tl.values = true := by
  decide +kernel
theorem c3981tr_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981tr.values = true := by
  decide +kernel
theorem c3981t_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3981tl c3981tr (by decide +kernel) c3981tl_closed c3981tr_closed
noncomputable def c3981 : VerifiedNonhalting4 := ⟨c3981M,
  GhostNGram.check_neverHalts c3981M c3981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3981t_closed)⟩
noncomputable def c3982M : Machine 4 := unpackMachine4 6350567477
noncomputable def c3982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cffce00cfc0e3fcbff2f3383f203c70f13ff003033f3cfcfff33f2
noncomputable def c3982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33f00f033c3cfffcf3f33fcfcf3c3cccf30fcc00f
noncomputable def c3982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3982tl c3982tr
noncomputable def c3982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3982t⟩
theorem c3982tl_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982tl.values = true := by
  decide +kernel
theorem c3982tr_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982tr.values = true := by
  decide +kernel
theorem c3982t_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3982tl c3982tr (by decide +kernel) c3982tl_closed c3982tr_closed
noncomputable def c3982 : VerifiedNonhalting4 := ⟨c3982M,
  GhostNGram.check_neverHalts c3982M c3982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3982t_closed)⟩
noncomputable def c3983M : Machine 4 := unpackMachine4 8910567477
noncomputable def c3983tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc8f0fcfc3f000f13fcf3ff3c000c00f3c0fcf030fc
noncomputable def c3983tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3ff0f30cf3cf3cffc03bc0333cfcbf3f23c038f0f3
noncomputable def c3983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c3983tl c3983tr
noncomputable def c3983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3983t⟩
theorem c3983tl_closed : every (GhostNGram.checkLocal c3983M c3983S 2) c3983tl.values = true := by
  decide +kernel
theorem c3983tr_closed : every (GhostNGram.checkLocal c3983M c3983S 2) c3983tr.values = true := by
  decide +kernel
theorem c3983t_closed : every (GhostNGram.checkLocal c3983M c3983S 2) c3983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c3983tl c3983tr (by decide +kernel) c3983tl_closed c3983tr_closed
noncomputable def c3983 : VerifiedNonhalting4 := ⟨c3983M,
  GhostNGram.check_neverHalts c3983M c3983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3983t_closed)⟩
noncomputable def c3984M : Machine 4 := unpackMachine4 11470567477
noncomputable def c3984t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cf3fc0333c3cc03f300fc8f00e000c030fc003c40f0e
noncomputable def c3984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3984t⟩
theorem c3984t_closed : every (GhostNGram.checkLocal c3984M c3984S 2) c3984t.values = true := by
  decide +kernel
noncomputable def c3984 : VerifiedNonhalting4 := ⟨c3984M,
  GhostNGram.check_neverHalts c3984M c3984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3984t_closed)⟩
noncomputable def c3985M : Machine 4 := unpackMachine4 12750567477
noncomputable def c3985tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0ef33bfce03c43f200c0cfc3ff3c0e
noncomputable def c3985tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3fccc0f3c3cf33330cfc330cccf33
noncomputable def c3985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3985tll c3985tlr
noncomputable def c3985trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cc0ff03c30fffcc00f0fcf3f33fcf00f
noncomputable def c3985trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccffc3c0cfc33fccf
noncomputable def c3985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3855) c3985trl c3985trr
noncomputable def c3985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3985tl c3985tr
noncomputable def c3985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3985t⟩
theorem c3985tll_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985tll.values = true := by
  decide +kernel
theorem c3985tlr_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985tlr.values = true := by
  decide +kernel
theorem c3985tl_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3985tll c3985tlr (by decide +kernel) c3985tll_closed c3985tlr_closed
theorem c3985trl_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985trl.values = true := by
  decide +kernel
theorem c3985trr_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985trr.values = true := by
  decide +kernel
theorem c3985tr_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3855) c3985trl c3985trr (by decide +kernel) c3985trl_closed c3985trr_closed
theorem c3985t_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3985tl c3985tr (by decide +kernel) c3985tl_closed c3985tr_closed
noncomputable def c3985 : VerifiedNonhalting4 := ⟨c3985M,
  GhostNGram.check_neverHalts c3985M c3985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3985t_closed)⟩
noncomputable def c3986M : Machine 4 := unpackMachine4 15310567477
noncomputable def c3986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30ffc3f2f03bcfc00c0cfc03c7033
noncomputable def c3986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3986t⟩
theorem c3986t_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986t.values = true := by
  decide +kernel
noncomputable def c3986 : VerifiedNonhalting4 := ⟨c3986M,
  GhostNGram.check_neverHalts c3986M c3986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3986t_closed)⟩
noncomputable def c3987M : Machine 4 := unpackMachine4 19150567477
noncomputable def c3987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffcf3f0ffcfff0cfc0ec0cc0f100c0cfc0fc8cf3
noncomputable def c3987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3987t⟩
theorem c3987t_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987t.values = true := by
  decide +kernel
noncomputable def c3987 : VerifiedNonhalting4 := ⟨c3987M,
  GhostNGram.check_neverHalts c3987M c3987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3987t_closed)⟩
noncomputable def c3988M : Machine 4 := unpackMachine4 25550567477
noncomputable def c3988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfcceff3b03303c43f200c0cfc3ff3c0e
noncomputable def c3988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fff03f0fccff3ffcf0ff
noncomputable def c3988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3988tl c3988tr
noncomputable def c3988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3988t⟩
theorem c3988tl_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tl.values = true := by
  decide +kernel
theorem c3988tr_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tr.values = true := by
  decide +kernel
theorem c3988t_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3988tl c3988tr (by decide +kernel) c3988tl_closed c3988tr_closed
noncomputable def c3988 : VerifiedNonhalting4 := ⟨c3988M,
  GhostNGram.check_neverHalts c3988M c3988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3988t_closed)⟩
noncomputable def c3989M : Machine 4 := unpackMachine4 2580999477
noncomputable def c3989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333403103c70f1f0f0cfc00c3c3030f3cfc
noncomputable def c3989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2f0383f2f0c80f2c3cb3f2
noncomputable def c3989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3989tl c3989tr
noncomputable def c3989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3989t⟩
theorem c3989tl_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989tl.values = true := by
  decide +kernel
theorem c3989tr_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989tr.values = true := by
  decide +kernel
theorem c3989t_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3989tl c3989tr (by decide +kernel) c3989tl_closed c3989tr_closed
noncomputable def c3989 : VerifiedNonhalting4 := ⟨c3989M,
  GhostNGram.check_neverHalts c3989M c3989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3989t_closed)⟩
noncomputable def c3990M : Machine 4 := unpackMachine4 1301039477
noncomputable def c3990tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3cf00fc33f0fcc00f000c3c300cc30f0
noncomputable def c3990tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1fcf0cfcf0f033c3cf3cfc
noncomputable def c3990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c3990tll c3990tlr
noncomputable def c3990trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbf3233cbcf23f37fcdffc4ccdf337c32
noncomputable def c3990trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ffce0c3cf0ff3383ceffcbc0efc38fce
noncomputable def c3990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3990trl c3990trr
noncomputable def c3990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3990tl c3990tr
noncomputable def c3990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3990t⟩
theorem c3990tll_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990tll.values = true := by
  decide +kernel
theorem c3990tlr_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990tlr.values = true := by
  decide +kernel
theorem c3990tl_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c3990tll c3990tlr (by decide +kernel) c3990tll_closed c3990tlr_closed
theorem c3990trl_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990trl.values = true := by
  decide +kernel
theorem c3990trr_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990trr.values = true := by
  decide +kernel
theorem c3990tr_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3990trl c3990trr (by decide +kernel) c3990trl_closed c3990trr_closed
theorem c3990t_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3990tl c3990tr (by decide +kernel) c3990tl_closed c3990tr_closed
noncomputable def c3990 : VerifiedNonhalting4 := ⟨c3990M,
  GhostNGram.check_neverHalts c3990M c3990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3990t_closed)⟩
noncomputable def c3991M : Machine 4 := unpackMachine4 2581039477
noncomputable def c3991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3f00f1c3c7c3c00c3c3030f0cfc
noncomputable def c3991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fff2f0c83f23fcbc0e
noncomputable def c3991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3991tl c3991tr
noncomputable def c3991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3991t⟩
theorem c3991tl_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991tl.values = true := by
  decide +kernel
theorem c3991tr_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991tr.values = true := by
  decide +kernel
theorem c3991t_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3991tl c3991tr (by decide +kernel) c3991tl_closed c3991tr_closed
noncomputable def c3991 : VerifiedNonhalting4 := ⟨c3991M,
  GhostNGram.check_neverHalts c3991M c3991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3991t_closed)⟩
noncomputable def c3992M : Machine 4 := unpackMachine4 3861039477
noncomputable def c3992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdf0c80f1c3c4ccdf0f0cfc00c3c3030f3cfc
noncomputable def c3992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f3fcbff2c3c83f2cfcbc0e
noncomputable def c3992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3992tl c3992tr
noncomputable def c3992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3992t⟩
theorem c3992tl_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992tl.values = true := by
  decide +kernel
theorem c3992tr_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992tr.values = true := by
  decide +kernel
theorem c3992t_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3992tl c3992tr (by decide +kernel) c3992tl_closed c3992tr_closed
noncomputable def c3992 : VerifiedNonhalting4 := ⟨c3992M,
  GhostNGram.check_neverHalts c3992M c3992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3992t_closed)⟩
noncomputable def c3993M : Machine 4 := unpackMachine4 7701039477
noncomputable def c3993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3337ffc03c7cfcfcf0cfc3ff3c3c00f0c3cf3c0030f0c3f30ffc0f3c
noncomputable def c3993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3fccef03bf0eff383f2fccbcf2f0c8fcdff34c323ccbff2
noncomputable def c3993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3993tl c3993tr
noncomputable def c3993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3993t⟩
theorem c3993tl_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993tl.values = true := by
  decide +kernel
theorem c3993tr_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993tr.values = true := by
  decide +kernel
theorem c3993t_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3993tl c3993tr (by decide +kernel) c3993tl_closed c3993tr_closed
noncomputable def c3993 : VerifiedNonhalting4 := ⟨c3993M,
  GhostNGram.check_neverHalts c3993M c3993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3993t_closed)⟩
noncomputable def c3994M : Machine 4 := unpackMachine4 10261039477
noncomputable def c3994tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cd0f3f000f10f0f3fff00c0f030fcff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c3994tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f3cc380c0e3f038ff0e00fc8f3323fcc8f0323cf34ffcd3f0c8f00e
noncomputable def c3994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c3994tl c3994tr
noncomputable def c3994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3994t⟩
theorem c3994tl_closed : every (GhostNGram.checkLocal c3994M c3994S 2) c3994tl.values = true := by
  decide +kernel
theorem c3994tr_closed : every (GhostNGram.checkLocal c3994M c3994S 2) c3994tr.values = true := by
  decide +kernel
theorem c3994t_closed : every (GhostNGram.checkLocal c3994M c3994S 2) c3994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c3994tl c3994tr (by decide +kernel) c3994tl_closed c3994tr_closed
noncomputable def c3994 : VerifiedNonhalting4 := ⟨c3994M,
  GhostNGram.check_neverHalts c3994M c3994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3994t_closed)⟩
noncomputable def c3995M : Machine 4 := unpackMachine4 15381039477
noncomputable def c3995tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c3995tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff133c7cf13fc7ffc33f3cfc3ff00f1
noncomputable def c3995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c3995tll c3995tlr
noncomputable def c3995trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff233cbcf20fcbc32f334fcdff37f32
noncomputable def c3995trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fff3833f3cfc3cef03bf0ef338fce
noncomputable def c3995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3995trl c3995trr
noncomputable def c3995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3995tl c3995tr
noncomputable def c3995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3995t⟩
theorem c3995tll_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995tll.values = true := by
  decide +kernel
theorem c3995tlr_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995tlr.values = true := by
  decide +kernel
theorem c3995tl_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c3995tll c3995tlr (by decide +kernel) c3995tll_closed c3995tlr_closed
theorem c3995trl_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995trl.values = true := by
  decide +kernel
theorem c3995trr_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995trr.values = true := by
  decide +kernel
theorem c3995tr_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3995trl c3995trr (by decide +kernel) c3995trl_closed c3995trr_closed
theorem c3995t_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3995tl c3995tr (by decide +kernel) c3995tl_closed c3995tr_closed
noncomputable def c3995 : VerifiedNonhalting4 := ⟨c3995M,
  GhostNGram.check_neverHalts c3995M c3995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3995t_closed)⟩
noncomputable def c3996M : Machine 4 := unpackMachine4 16661039477
noncomputable def c3996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfc3f233cbcf2f03bccd03c4ccdf0f0030f0c0c3c33f3c32
noncomputable def c3996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3996t⟩
theorem c3996t_closed : every (GhostNGram.checkLocal c3996M c3996S 1) c3996t.values = true := by
  decide +kernel
noncomputable def c3996 : VerifiedNonhalting4 := ⟨c3996M,
  GhostNGram.check_neverHalts c3996M c3996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3996t_closed)⟩
noncomputable def c3997M : Machine 4 := unpackMachine4 20501039477
noncomputable def c3997tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cffc003c30f00f000c3c30fcc3cf0
noncomputable def c3997tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdfff00f10fc7cfcfcf00fc33f0ffc
noncomputable def c3997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3997tll c3997tlr
noncomputable def c3997trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2fccbcf20fcbc323f37fcd30c8f32
noncomputable def c3997trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffccef038f0efc3bfce
noncomputable def c3997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3997trl c3997trr
noncomputable def c3997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3997tl c3997tr
noncomputable def c3997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3997t⟩
theorem c3997tll_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tll.values = true := by
  decide +kernel
theorem c3997tlr_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tlr.values = true := by
  decide +kernel
theorem c3997tl_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3997tll c3997tlr (by decide +kernel) c3997tll_closed c3997tlr_closed
theorem c3997trl_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997trl.values = true := by
  decide +kernel
theorem c3997trr_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997trr.values = true := by
  decide +kernel
theorem c3997tr_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3997trl c3997trr (by decide +kernel) c3997trl_closed c3997trr_closed
theorem c3997t_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3997tl c3997tr (by decide +kernel) c3997tl_closed c3997tr_closed
noncomputable def c3997 : VerifiedNonhalting4 := ⟨c3997M,
  GhostNGram.check_neverHalts c3997M c3997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3997t_closed)⟩
noncomputable def c3998M : Machine 4 := unpackMachine4 23061039477
noncomputable def c3998tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c3998tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334ffcfcf0cfcf3f3ffc
noncomputable def c3998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3998tll c3998tlr
noncomputable def c3998trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fc80f2ff37c32fcc8cf2
noncomputable def c3998trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffccefc380ce333bfce
noncomputable def c3998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3998trl c3998trr
noncomputable def c3998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3998tl c3998tr
noncomputable def c3998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3998t⟩
theorem c3998tll_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998tll.values = true := by
  decide +kernel
theorem c3998tlr_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998tlr.values = true := by
  decide +kernel
theorem c3998tl_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3998tll c3998tlr (by decide +kernel) c3998tll_closed c3998tlr_closed
theorem c3998trl_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998trl.values = true := by
  decide +kernel
theorem c3998trr_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998trr.values = true := by
  decide +kernel
theorem c3998tr_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3998trl c3998trr (by decide +kernel) c3998trl_closed c3998trr_closed
theorem c3998t_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3998tl c3998tr (by decide +kernel) c3998tl_closed c3998tr_closed
noncomputable def c3998 : VerifiedNonhalting4 := ⟨c3998M,
  GhostNGram.check_neverHalts c3998M c3998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3998t_closed)⟩
noncomputable def c3999M : Machine 4 := unpackMachine4 2581079477
noncomputable def c3999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f0fcbc0e33cbcfdf0cbcf203c4cfcc0c4c3c00c3c30f0f0cfd
noncomputable def c3999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3999t⟩
theorem c3999t_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999t.values = true := by
  decide +kernel
noncomputable def c3999 : VerifiedNonhalting4 := ⟨c3999M,
  GhostNGram.check_neverHalts c3999M c3999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3999t_closed)⟩
noncomputable def c4000M : Machine 4 := unpackMachine4 15381079477
noncomputable def c4000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3c33f3c31f0f033c00c3c3030f0f3c
noncomputable def c4000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff038ccef33bcf2f3f7c3233c83f2
noncomputable def c4000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4000tl c4000tr
noncomputable def c4000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4000t⟩
theorem c4000tl_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000tl.values = true := by
  decide +kernel
theorem c4000tr_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000tr.values = true := by
  decide +kernel
theorem c4000t_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4000tl c4000tr (by decide +kernel) c4000tl_closed c4000tr_closed
noncomputable def c4000 : VerifiedNonhalting4 := ⟨c4000M,
  GhostNGram.check_neverHalts c4000M c4000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4000t_closed)⟩
noncomputable def c4001M : Machine 4 := unpackMachine4 1301119477
noncomputable def c4001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133f7cfcc3f0cfc03c4c3cf0f003c00c3c30c0f00fc
noncomputable def c4001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff0383cfcf3cff2ffc83f230cbc32cfc8c0e
noncomputable def c4001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4001tl c4001tr
noncomputable def c4001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4001t⟩
theorem c4001tl_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001tl.values = true := by
  decide +kernel
theorem c4001tr_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001tr.values = true := by
  decide +kernel
theorem c4001t_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4001tl c4001tr (by decide +kernel) c4001tl_closed c4001tr_closed
noncomputable def c4001 : VerifiedNonhalting4 := ⟨c4001M,
  GhostNGram.check_neverHalts c4001M c4001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4001t_closed)⟩
noncomputable def c4002M : Machine 4 := unpackMachine4 7701119477
noncomputable def c4002tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c4002tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc03c7cfc3cf3f3c33f0ffc
noncomputable def c4002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c4002tll c4002tlr
noncomputable def c4002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fccef03bf0eff38ff2f3c83f2fcc8ffdfff7c3233cbff2
noncomputable def c4002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4002tl c4002tr
noncomputable def c4002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4002t⟩
theorem c4002tll_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002tll.values = true := by
  decide +kernel
theorem c4002tlr_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002tlr.values = true := by
  decide +kernel
theorem c4002tl_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c4002tll c4002tlr (by decide +kernel) c4002tll_closed c4002tlr_closed
theorem c4002tr_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002tr.values = true := by
  decide +kernel
theorem c4002t_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4002tl c4002tr (by decide +kernel) c4002tl_closed c4002tr_closed
noncomputable def c4002 : VerifiedNonhalting4 := ⟨c4002M,
  GhostNGram.check_neverHalts c4002M c4002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4002t_closed)⟩
noncomputable def c4003M : Machine 4 := unpackMachine4 10261119477
noncomputable def c4003tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f000f10c0f03c3c0c3f3ff30fcfc00c30000c3f030ff0c3fff0
noncomputable def c4003tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf3f0380f0e3fc38ff3200fc8f0323f3f4fffd3f0c8f00e
noncomputable def c4003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c4003tl c4003tr
noncomputable def c4003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c4003t⟩
theorem c4003tl_closed : every (GhostNGram.checkLocal c4003M c4003S 2) c4003tl.values = true := by
  decide +kernel
theorem c4003tr_closed : every (GhostNGram.checkLocal c4003M c4003S 2) c4003tr.values = true := by
  decide +kernel
theorem c4003t_closed : every (GhostNGram.checkLocal c4003M c4003S 2) c4003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c4003tl c4003tr (by decide +kernel) c4003tl_closed c4003tr_closed
noncomputable def c4003 : VerifiedNonhalting4 := ⟨c4003M,
  GhostNGram.check_neverHalts c4003M c4003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4003t_closed)⟩
noncomputable def c4004M : Machine 4 := unpackMachine4 14101119477
noncomputable def c4004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff0fcbcfdf0cbc0e03c4cfcf3f0c3c00c3c30f0f0cfd
noncomputable def c4004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4004t⟩
theorem c4004t_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004t.values = true := by
  decide +kernel
noncomputable def c4004 : VerifiedNonhalting4 := ⟨c4004M,
  GhostNGram.check_neverHalts c4004M c4004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4004t_closed)⟩
noncomputable def c4005M : Machine 4 := unpackMachine4 15381119477
noncomputable def c4005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff03bc320fc83ff33f4cfc03c4c3c00c3c30f0f3cfd
noncomputable def c4005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4005t⟩
theorem c4005t_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005t.values = true := by
  decide +kernel
noncomputable def c4005 : VerifiedNonhalting4 := ⟨c4005M,
  GhostNGram.check_neverHalts c4005M c4005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4005t_closed)⟩
noncomputable def c4006M : Machine 4 := unpackMachine4 16661119477
noncomputable def c4006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7f3c33f00f1f0f033c00c3c3030f0f3c
noncomputable def c4006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcce0ffcfff0fcbc0ef0c8cf2f3c8cce
noncomputable def c4006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4006tl c4006tr
noncomputable def c4006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4006t⟩
theorem c4006tl_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006tl.values = true := by
  decide +kernel
theorem c4006tr_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006tr.values = true := by
  decide +kernel
theorem c4006t_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4006tl c4006tr (by decide +kernel) c4006tl_closed c4006tr_closed
noncomputable def c4006 : VerifiedNonhalting4 := ⟨c4006M,
  GhostNGram.check_neverHalts c4006M c4006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4006t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
