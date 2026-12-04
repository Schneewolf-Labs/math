import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c885M : Machine 4 := unpackMachine4 285900477
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc7c3f10cfc703f1c03c403f130fc7f0cccc330f0cc0c03000300c0c330300c33000f1
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00f30033c00fc003c000cc0030c00fc00e30008c00e303f7f3f1003f700fdf03f40003
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 2) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 541900477
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300c00e000b002c0380f10fc4c0c00c0c3033300fd
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 925900477
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cff03330008c00e0c0cc00f100fc4300c000c030300c33000fd
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 2) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 1181900477
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13c30ccc03c4f3000c0c300cc0c0c
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cc380ce30cf0c2c00b302030b00e
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 173900477
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc7f0cc300c400f10c03030cc000c03030cc0c0f0cc
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00cc002300fbc03e003f4c0fdccfc4f3f1fcfc7c0fd
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 237900477
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc7f0cc003c403f10c03030cc000c03030cc0c0f0cc
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300330008c03ef00f8c0fd3cfc7f3f1003f7c0fd
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 301900477
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc7c3f100fc400f1c03c703f13c33030cccc3333030000c030300c033f0cc
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3000f30030000cc03ef00fb0003f03f700fd303f7f3f1ccfc4f3f1003f4c002
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 2) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 557900477
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00c00fd30008c03e0c33000f1000c030300c03003f1
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 2) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 877900477
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f10cfc4f0ccfc33000f10c033300c000c03030cc0c030cc
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0ccf002300fbc03e303f7c0fd3cfc7f3f1003f4c002
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 2) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 941900477
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f1ccfc7f0cc003c403f10c03030cc000c03030cc0c0f0cc
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cfc03ecc0ccf033f03f4c002fcfc400fd303f4c03e
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 1069900477
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fc700f100fc7f0cccc330f0cc003c7c0ccc0330c0cc0c03000300c0c330300033030cc
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0cfc03e0c0cf003e30008003e300f8c0fd003f700fd3cfc7c3f10cfc733f1fcfc7c0fd
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 1133900477
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f1fc33000f100fc430cc000c030300c030f0cc
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ccc03ef00fbc0fdfcfc400fd303f4c002
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 573900477
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd33300f10fc4c0c00c0c303cc0f0c
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f33e030f03e0c0b302c30833e
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 1213900477
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70023f300f10fc4c0c3c3033000c0c303cc0ccc
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcc3fecff8cf3c0fb33ec3083c2cf0b0fe
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 1108477
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf0b30203f7002c308c0c3c3033000c0c303cc00f1
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 68316477
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f700200380cc00c0c3030300f1
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 71516477
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fdc00800e033003100c0c3030300f1
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 74716477
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c002c00800e03300f100c0c3030300fd
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 77916477
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f002003800303300f100c0c3030300fd
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 84316477
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f700200380cc00c0c3030300f1
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 87516477
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fdc00800e033003100c0c3030300f1
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 90716477
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c002c00800e03300f100c0c3030300fd
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 93916477
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f002003800303300f100c0c3030300fd
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 100316477
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f700200f80cc00c0c3030300f1
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 106716477
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf83c3000b00230080cc03c400c00c0c3030300fd
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 116316477
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3f30c0c0330ccc33c03f000c0c3003c0ff0
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0f0c0fec3f83fec00803e0fc40fd0ff703e
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 119516477
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f700200f80cc00c0c3030300f1
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 122716477
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c03e0cf80c2c00b302c3080f13c300cc3cc003030c033030300fd
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 125916477
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c3000b00200f80cc03c400c00c0c3030300fd
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 129116477
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303f7002303003030c00f1
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 196316477
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c002c0080ce30300f100c0c3000300fd
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 199516477
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c3c00800e03380f100f4c0c00c0c3000c40fd
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 202716477
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f00200380ce03c40fd00c0c303030002
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 212316477
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0f0f30203f7002c308c0c3c3033000c0c303cc00f1
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 215516477
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0f0f00203f43fd0338c0c0cc4cf000c0c303fc00f1
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 218716477
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0f0f302c008302c308f0c03c4f3000c0c3030300fd
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 221916477
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30338303030b002cc0b0c203c4c0c3c3033000c0c303cc00fd
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 228316477
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f00203f80f100c0c3030300fd
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 234716477
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0230f80fe03c40fd00c0c303033002
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 244316477
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030ccc3f303f000c0c3033c0ff0
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3f83fecffb03e03f43fdc0080fe
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 250716477
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0fe0ff83c2cc0b0c2cf080fd3c300f13cc003030c03303033002
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 253916477
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f00203f80f100c0c3030300fd
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 1537116477
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c002c0083c330300f100c0c3000300fd
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 2817116477
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cfc0080c30f0c0f100f4c0c00c0c3000c40fd
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 7937116477
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3033f30203f7002c308c0c3c3033000c0c303cc00f1
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 10497116477
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3033f302c008302c308f0c03c4f3000c0c3030300fd
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 14337116477
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0020f0c0f100c0c3030300fd
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 15617116477
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f70020f0c0f100c0c303030c3d
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 23297116477
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fc3c2cc0b0c2cf080fd3c300f13cc003030c03303033002
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 385116477
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c20f0f30203f7002c308c0c3c3033000c0c303cc00f1
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 449116477
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020f0c0f103f43fd3fc0c0c00c0c3033c0331
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 513116477
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c20f0f302c008302c308f0c03c4f3000c0c3030300fd
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 577116477
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c3cf0b302c30800303f4f0c03c4f3000c0c303033002
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 708316477
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1303c430cc3c333f0cccc0c0300c000c300300c0c3300c
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcc03f30cfcf33f330008c00e003f4c0fdf03f7c00e
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 2) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 711516477
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfdc03f400f1fc3330031c03c430cccc3333030000c030300c030f0cc
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f3f0fcc33f3ccfcc03f3c0fccc00ef03f4c002f0038c3f3
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 717916477
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fd303f700f1fc33000f1003f430cccc3333030000c030300c030f0cc
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f3f0fcc33f3ccfcc03f3c0fcfc00e30008c00ec00ccc3f3
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 2) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 724316477
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303f7002c038ccc00c0c3030300f1
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 730716477
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0383f3000b0023008ccc03c400c00c0c3030300fd
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 740316477
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd3c333f0cc003c4300c000c03030cc0c030cc
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcc33f33cfcfc03ef03f4c002300f803f3
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 2) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 2) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 2) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 756316477
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c3fb3fec0080fd0ff703e3f30c0c3330cf000c0c303fc00f1
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 762716477
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10c30f0c3330f3000c0c300cc0c0c
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03eccfb0c2c00b3020308cc2
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 5889116477
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0fcf00200cc00f03f4c3103c7c3000c0c303030cfd
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 8449116477
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3c20fcf3023ff7002c3080fd3c300f13cc003030c03303030cfd
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 11009116477
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3c20fcf302c008302c308cfd03c40fd303003030c0f303c30ffd
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 18689116477
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c40fd33f4c0c00c0c30f0c3c31
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 23809116477
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f0c03c4f3000c0c300cc0c0c
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3c20fcf0c23ff7002cc083c2
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 839516477
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f4c03df00f400fd0c033c031000c03030cc0c000f1
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcff0f300fccf3f3fc33830f33c03bf00e0c338f0f3
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 2) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 852316477
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c308ccecc080fdc0080c23c30c0c0c3033000c0c303cc00f1
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 855516477
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40f100f4c0c00c0c303cc0f0c
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce03ccc0ec00b302c308f0e
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 858716477
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33383f3c30b002cc0830e03f4f0c03c4f3000c0c303030002
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 884316477
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ccc0f30fcc0fc0ff000c0c3033c0c0c
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fecff8ffe03fb0fe0ff7002c0f8cfe
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 887516477
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf00233f8ffe03c40fd00c0c3030303fd
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 890716477
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f0c03c4f3000c0c300cc0c0c
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ffb3c2cc0b0c20f08cfe
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 3457116477
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdc00b0fdc0f40fd33f703103c7c3000c0c3030330f1
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fff3f03f3f3f3cc3f33fccccf
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 8577116477
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccfc3083f3cc080fdc0080c23c30c0c0c3033000c0c303cc00f1
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 16257116477
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03f70020fcc0f100c0c303033c3d
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 22657116477
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fff0020fcccff03c40fd00c0c3030303fd
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 1028316477
noncomputable def c962tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2abc033ed5000280067a8f5ba0019ea0002bea950c000000006000003ea9180000a0001433d660000c98
noncomputable def c962tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04b153eb3df88c54facf7e2318beb356cf5ba0001590058beb356c2c62facd5b00553eb3df8
noncomputable def c962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2383439264596) c962tll c962tlr
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8abc67d676c00019f54832abc67d676cb1519f5f4e015467d7c995eb000663e8c5467d7d38055000030257ac0067ac55eb00cfaf52c6359ee2a400000cfa95000b59ee2a4058d67b8a98c6359ee2a6dd50000302
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89272961) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xcfabeb3019efaa40030000), (unpackWindows 12 3 5 0x8abc557bd6eabd68c6258c4058c62a2c5402a80028000), c962t⟩
theorem c962tll_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tll.values = true := by
  decide +kernel
theorem c962tlr_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tlr.values = true := by
  decide +kernel
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2383439264596) c962tll c962tlr (by decide +kernel) c962tll_closed c962tlr_closed
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89272961) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 1031516477
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f400fd0ff3000f103fc43ff00c03033f0000c0303003fc033cc
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcccff3303cc03f330fccc0ce30f3b0ffdc0ff40ffd30008cfce
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 1034716477
noncomputable def c964tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaf8edea15cc80147a867320051ea0002be2950c000000006000003e29180000a000143000280067a8
noncomputable def c964tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5732f8ed5715cc801455c673200515715c93e3bbb06732f8edea15c90014bb067240052ec19c93e3bbb0
noncomputable def c964tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1498069317544) c964tlll c964tllr
noncomputable def c964tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ab91ddf3272ae0297cc993380a5f324000476f8950000000ca0400045232810000033e254aae0297cc9
noncomputable def c964tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540000c0b2ae476f8e593391dbe3964ce028f8e593391ddf324aae028f8e5cab80a3e394aae476f8e5
noncomputable def c964tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482756545737) c964tlrl c964tlrr
noncomputable def c964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1772947223900) c964tll c964tlr
noncomputable def c964trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5724f8ed8f95c9001463e672400518f95c9000663e015467c789805551f1e260155b7c78999c9000663e
noncomputable def c964trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcab91dbe51a4ce028f9462ab91dbe518aae028f9462ab8033e51b2ae00cf9469338033e51b2ae028f946
noncomputable def c964trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1772007700030) c964trll c964trlr
noncomputable def c964trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe499b7c77cc0556df1df3e655b7c77cf99551f1df30001b7c520c05551f1df3e49947c77cf9266df1e6ee49947c79bb9956df1e6ee49867c79bb9950000a52e498000294b99519f1e6ee65547c79b800019f1483
noncomputable def c964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2529273772358) c964trl c964trr
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3927210723866) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf8ec00a6df1a3e267c63b7828f019ef8a40030000), (unpackWindows 12 3 5 0x93399570aae33995732ce495c9724ce65402a80028000), c964t⟩
theorem c964tlll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlll.values = true := by
  decide +kernel
theorem c964tllr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tllr.values = true := by
  decide +kernel
theorem c964tll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1498069317544) c964tlll c964tllr (by decide +kernel) c964tlll_closed c964tllr_closed
theorem c964tlrl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlrl.values = true := by
  decide +kernel
theorem c964tlrr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlrr.values = true := by
  decide +kernel
theorem c964tlr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482756545737) c964tlrl c964tlrr (by decide +kernel) c964tlrl_closed c964tlrr_closed
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1772947223900) c964tll c964tlr (by decide +kernel) c964tll_closed c964tlr_closed
theorem c964trll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trll.values = true := by
  decide +kernel
theorem c964trlr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trlr.values = true := by
  decide +kernel
theorem c964trl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1772007700030) c964trll c964trlr (by decide +kernel) c964trll_closed c964trlr_closed
theorem c964trr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trr.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2529273772358) c964trl c964trr (by decide +kernel) c964trl_closed c964trr_closed
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3927210723866) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 1044316477
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ccc3f300f10fc0c0c00c0c303cc0f0c
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cc3b0cecf3b3c2c00b302c30b00e
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 1050716477
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40fd3330fcc03c400c3030f3000c0c300fc0f0c
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf383f3c03b30ec338f02c308302c008c02cc0b3c2
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 1053916477
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f103f4fcc0330ccc03c43f03030f3000c0c3003c0f0c
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf330fcc033c33b3ce30cf00e0c3b3c2cc0b0c2003b30e
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 1060316477
noncomputable def c968tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x318e8003a6c563a005e9b000280067a82aba033e93158e8003a6c000a0001430002be6950c00000000603b4680001800000f9a4603b468000b98
noncomputable def c968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1348ca0558c5f71c74c6317dc71d00000003281c6303dc71d00555f71c7401543dc71d0aac0f71c7456303dc71d0aac5f71c74
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3405506509420) c968tll c968tlr
noncomputable def c968trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x158c007bec6c63001efb1805519f3ea657680019af8aac007bec6c768005f6d405500003025768000f6d71da0003db55768005f6d71da000068e
noncomputable def c968trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc63a0bee34f18e807b8d32aba0bee34d58e82fb8d3000067cd20caae807b8d356300befb1b18c02fbec6c7680001b7958e807b8d3
noncomputable def c968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733368794822) c968trl c968trr
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 850325) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2fb00f6005ccf980cf7cd200180018000), (unpackWindows 11 3 5 0x18c7558e955dc630ac60aac63b4576802a80028000), c968t⟩
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tll.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlr.values = true := by
  decide +kernel
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3405506509420) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968trl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trl.values = true := by
  decide +kernel
theorem c968trr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trr.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733368794822) c968trl c968trr (by decide +kernel) c968trl_closed c968trr_closed
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 850325) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 1076316477
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30c0c33303f000c0c3033c0ff0
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0fecffb0020fc40fd0ff703e
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 1082716477
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f103f4fcc3c30ccc03c43f0303033000c0c303cc030c
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f3c0fb33ec3f83c2cf0b0c2cc080c23308fc2
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 1085916477
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10f30fcc03c4c0c00c0c300fc0ccc
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff8cf30fcf0fec00b03e03f83fe
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 1092316477
noncomputable def c972tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb8b80146a8962e0051aa0b8900146a896240051aa2f8900146a8000b46c7090002c5f1c2400000000600002800050c000a66c709000280066a8
noncomputable def c972tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb8919b1c3c962466c70f0b8b8014534962e00514d2f8b80145342e2400514d258900145342e2400194d25890006534be2400194d2f890014534
noncomputable def c972tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3267262236328) c972tlll c972tllr
noncomputable def c972tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb8945f1c3c962517c70f0b8bd1b1c3c962f46c70f2f8bd1b1c3c2e2546c70f258951b1c3c2e2e66c70f258b99b1c3cbe2e66c70f2f8951b1c3c
noncomputable def c972tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5c028dbc9c4b00a36f2400000cd8950000d8be2540003e2f8950000000ca0400036292812e2f17c70f258bc5f1c3cbe2f17c70f00003e29281
noncomputable def c972tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3266664406076) c972tlrl c972tlrr
noncomputable def c972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3266618006588) c972tll c972tlr
noncomputable def c972trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5c362f8ddc4b0d8be37405c028d8ddc4b00a3637717c028d8dd0170f8bef2712c3e2fbc90170d8bef2712c362fbc9c5f0d8bef2717c3e2fbc9
noncomputable def c972trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x312c028d946c5f00a3651b12c00cd946c5f0033651805c028d94601540000c0b1250000a1a0170f8be37712c3e2f8ddc5f0f8be37405c00cd946
noncomputable def c972trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3400597174493) c972trll c972trlr
noncomputable def c972trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d1b17e32e2546c5f8f1750000a52000066c520c00045f1483c4b0f8be51b17c3e2f946c4b0d8be51b17c362f9460170f8be51b1250000a52
noncomputable def c972trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x258bc5f17e3be2f17c5f8e58945f17e3be2517c5f8cb8bc5f17e3be2f46c5f8c002c5f17e3be2546c5f8cb8bd1b17e3962f46c5f8cb8945f17e3
noncomputable def c972trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2579481958371) c972trrl c972trrr
noncomputable def c972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24752879942) c972trl c972trr
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3400543034313) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xa45f1a36266c5f17b62f051a03340030000), (unpackWindows 11 3 5 0x18be312c00b8be2f2c5cb8bdf1296245c480028000), c972t⟩
theorem c972tlll_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tlll.values = true := by
  decide +kernel
theorem c972tllr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tllr.values = true := by
  decide +kernel
theorem c972tll_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3267262236328) c972tlll c972tllr (by decide +kernel) c972tlll_closed c972tllr_closed
theorem c972tlrl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tlrl.values = true := by
  decide +kernel
theorem c972tlrr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tlrr.values = true := by
  decide +kernel
theorem c972tlr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3266664406076) c972tlrl c972tlrr (by decide +kernel) c972tlrl_closed c972tlrr_closed
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3266618006588) c972tll c972tlr (by decide +kernel) c972tll_closed c972tlr_closed
theorem c972trll_closed : every (GhostNGram.checkLocal c972M c972S 2) c972trll.values = true := by
  decide +kernel
theorem c972trlr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972trlr.values = true := by
  decide +kernel
theorem c972trl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3400597174493) c972trll c972trlr (by decide +kernel) c972trll_closed c972trlr_closed
theorem c972trrl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972trrl.values = true := by
  decide +kernel
theorem c972trrr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972trrr.values = true := by
  decide +kernel
theorem c972trr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2579481958371) c972trrl c972trrr (by decide +kernel) c972trrl_closed c972trrr_closed
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24752879942) c972trl c972trr (by decide +kernel) c972trl_closed c972trr_closed
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3400543034313) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 1095516477
noncomputable def c973tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5880cdd64000a0019ea0b18800dd648c620037590002800050c000000006035428000180d52e000060000299f3d24
noncomputable def c973tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbaa00066bd8ea8000e65400000cf9958ea80002e640003e692818c6201cf5923aa00002810000000ca063aa000068d
noncomputable def c973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762491387236) c973tll c973tlr
noncomputable def c973trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x231d0000a362c6239e63a63188e798e901540000c0800299b98e9016206e63a4b1881b98e98c6206e63a40588e798e9
noncomputable def c973trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c7401cf34c05d00cdcd32c7401cf34cb1d000dcd38c74000e93805d00cfa4e000067cd20e31d000dcd3
noncomputable def c973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763698899510) c973trl c973trr
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2450815728093) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x33e601cc06780cd001a00180018000), (unpackWindows 9 3 5 0x463a2c7402ea3aa46312c6202c40028000), c973t⟩
theorem c973tll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tll.values = true := by
  decide +kernel
theorem c973tlr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tlr.values = true := by
  decide +kernel
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762491387236) c973tll c973tlr (by decide +kernel) c973tll_closed c973tlr_closed
theorem c973trl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trl.values = true := by
  decide +kernel
theorem c973trr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trr.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763698899510) c973trl c973trr (by decide +kernel) c973trl_closed c973trr_closed
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2450815728093) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 1098716477
noncomputable def c974tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x15e6c00162991b79b00058a646de50001664c1481b00058f2815e50001664c148140005993015e6c00163ca000054d14de240001400063ca0000518f4de240000000000c00000500000a0c0001563d37891b79b00058f28
noncomputable def c974tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x18f4c5400003d34531500000f4c91405481b4d14de74000000003140400004532450115e6d345379d1b79b58f4de745206d63d379d1481b18f4de7415e6c63d379d1b79b18f4de7415e6d63d379d1b79b4d14de74
noncomputable def c974tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 360755778390628) c974tlll c974tllr
noncomputable def c974tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x81b7914dd6d45e52045375b510057914dd6d45e5203d375b5181480f4dd6d45e6de45375b5179b78f4dd6d46052001665b5100578f4dd6d4606de01665b510057805996d45e6de01665b517948005996d4606de3d375b51
noncomputable def c974tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x81b7914d14db5e5204534536d0057914d14db5e5203d34536d81480f4d14db5e6de4534536d79b78f4d14db605200163d36d00578f4d14db606de0163d36d00578058f4db5e6de0163d36d79480058f4db606de3d34536d
noncomputable def c974tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 568586111769425) c974tlrl c974tlrr
noncomputable def c974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1161057045) c974tll c974tlr
noncomputable def c974trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x15e5163d38119b79458f4e0466de5063d38119481400058c3e15e5063d38119481418f4e04615e50001630f9b79400018c3e52050000630fa050c0000161a0052800001809e50c0000161a15e50000630f9b79400058c3e
noncomputable def c974trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x81480058f5138015e3d34544e81b78058f5138015e0163d44e79b78058f5139e5200163d44e79480018f5139e6de0063d44e81b78018f513948144d14e04615e5134538119b7944d14e04600578018f513a05200063d44e
noncomputable def c974trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 360727205699654) c974trll c974trlr
noncomputable def c974trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x63d3240c00004d14c9037943000005969e6ca0000165a81b280000596a050c0000165a7948114d15139e6de4534544e81b7914d1513a05203d34544e81b78f4d15139e5203d34544e0057914d1513a05204534544e
noncomputable def c974trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1b7944d14dd83520513453760d481458f4dd8315e5163d3760db79458f4dd8315e513453760c579b4d14d17b6de6d345345ed481b58f4d17b15e6d63d345edb79b58f4d17b00015345345ed481b4d14d17b
noncomputable def c974trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22967275899) c974trrl c974trrr
noncomputable def c974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 535317160678478) c974trl c974trr
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 568586111570797) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x59345358f4c63d345344f4d10163c018f000180000), (unpackWindows 13 3 6 0x205207948206de79b78015e5206db79b15e6d48146de505794000140000), c974t⟩
theorem c974tlll_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tlll.values = true := by
  decide +kernel
theorem c974tllr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tllr.values = true := by
  decide +kernel
theorem c974tll_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 360755778390628) c974tlll c974tllr (by decide +kernel) c974tlll_closed c974tllr_closed
theorem c974tlrl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tlrl.values = true := by
  decide +kernel
theorem c974tlrr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tlrr.values = true := by
  decide +kernel
theorem c974tlr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 568586111769425) c974tlrl c974tlrr (by decide +kernel) c974tlrl_closed c974tlrr_closed
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1161057045) c974tll c974tlr (by decide +kernel) c974tll_closed c974tlr_closed
theorem c974trll_closed : every (GhostNGram.checkLocal c974M c974S 2) c974trll.values = true := by
  decide +kernel
theorem c974trlr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974trlr.values = true := by
  decide +kernel
theorem c974trl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 360727205699654) c974trll c974trlr (by decide +kernel) c974trll_closed c974trlr_closed
theorem c974trrl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974trrl.values = true := by
  decide +kernel
theorem c974trrr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974trrr.values = true := by
  decide +kernel
theorem c974trr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22967275899) c974trrl c974trrr (by decide +kernel) c974trrl_closed c974trrr_closed
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 535317160678478) c974trl c974trr (by decide +kernel) c974trl_closed c974trr_closed
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 568586111570797) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 1108316477
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4c0c00c0c303cc0f0c
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cc3b0cecf3b3c2c00b302c30b00e
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 1114716477
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f40023f300f10fc4c0c3c30f3000c0c300030ccc
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce0fcf00ecc3b0ce3c0b0c23008302cc0b3c2
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 1117916477
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4fcc03c43f13030f0c00c0c303cc0ccc
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3ce30ccf33c03b30ecc0b0c2cf0b0ce
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 1124316477
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1003f73fccccf303fcc003c7300ccc3333030000c030300c03033cc
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcf33f300fcc33f303fccc0fe30ff8c00203ff4cffd300f8cffe
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 2) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 1140316477
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0fecffb00203f43fdc0f80f13330fcc3fc003030c0cf030303f1
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 1146716477
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40fd3330fcc03c4c0c0c3033000c0c303cc0f0c
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f3c0fb33ec3f83c2cf0b0c2cc080c23308fc2
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 1149916477
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcf0fec00b03ecff80fd03c43f1333003030c0c0c3f303fd
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 1153116477
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf083f3c30b002cc083c203c4c0c3c3033000c0c303cc00fd
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 1217116477
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303f7002303003030c00f1
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 1037948477
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc30c7c31c3c0c0c00c3c3003c0ccc
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f337002c03bff10fc73f13fc4ccd
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 541948477
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03c038003c008ccd000800e03c403130c7c3000c0c3030300cd
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 1181948477
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4ccd30c43313cc7cf03033f3000c3c3033c0f0c
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33033b0ce30cf0c2c03b3023f37002030b30e
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 573948477
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03c40cd30c4f0c00c4f31ffc3f30f3c3c3000c0c303cc0c0c
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3cffb33ec3f80c3c0fb3c200fb302c008302c30833e
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 1213948477
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c310cc4ff000c3c3033c0c0c
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cf03e0f370020f080fe
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 10817156477
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03cccdc008c0230c40f100c3c30303000d
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 11457156477
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c03c033c008c0203cc0f10034c0c00c3c3030c4ccd
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 23105156477
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd003c4030d00cc400310c0c40f310003033f00ffc0f030000c030300c3c0300c
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff300fc00c3000fc00ff00f0800c20c308000200f340fcd300080fc2
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 2) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 23169156477
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30d03340f130c43310034ff03033c3000c0c3033c0031
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0f0c03fc0fc3c2000c0c20f3700233080c3
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 23425156477
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30d3334f313c30c3103c7cf0ffc033000c3c30fcc0c0c
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0f0f03fccff3c23f0b0c2c00b30233080c3
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 23617156477
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd3f340f130c4f310c37ff03033f3000c3c30f3c0f0c
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f030c3c3ccfcfc2000ccc2cc0b0c2cf08303
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 23745156477
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c0fcccdc008cc230c40f100c3c30303030d
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
