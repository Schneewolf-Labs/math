import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c3982M : Machine 4 := unpackMachine4 21823700677
noncomputable def c3982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c40f10fc4cfc00c0c3030f0ffc
noncomputable def c3982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff8cff0ffccfe0f37c32f0fbcfe
noncomputable def c3982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3982tl c3982tr
noncomputable def c3982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3982t⟩
theorem c3982tl_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982tl.values = true := by
  decide +kernel
theorem c3982tr_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982tr.values = true := by
  decide +kernel
theorem c3982t_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3982tl c3982tr (by decide +kernel) c3982tl_closed c3982tr_closed
noncomputable def c3982 : VerifiedNonhalting4 := ⟨c3982M,
  GhostNGram.check_neverHalts c3982M c3982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3982t_closed)⟩
noncomputable def c3983M : Machine 4 := unpackMachine4 21823716677
noncomputable def c3983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffe33fbcfe03ffc320fc43cd3ff003030f0cfc03c7c3e
noncomputable def c3983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3983t⟩
theorem c3983t_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983t.values = true := by
  decide +kernel
noncomputable def c3983 : VerifiedNonhalting4 := ⟨c3983M,
  GhostNGram.check_neverHalts c3983M c3983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3983t_closed)⟩
noncomputable def c3984M : Machine 4 := unpackMachine4 21823732677
noncomputable def c3984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc80f10fc43cd3cf0cfc00c033030f0ffc
noncomputable def c3984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe33fc3ff33fbcfeffcbc3efcf8ffe
noncomputable def c3984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3984tl c3984tr
noncomputable def c3984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3984t⟩
theorem c3984tl_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984tl.values = true := by
  decide +kernel
theorem c3984tr_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984tr.values = true := by
  decide +kernel
theorem c3984t_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3984tl c3984tr (by decide +kernel) c3984tl_closed c3984tr_closed
noncomputable def c3984 : VerifiedNonhalting4 := ⟨c3984M,
  GhostNGram.check_neverHalts c3984M c3984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3984t_closed)⟩
noncomputable def c3985M : Machine 4 := unpackMachine4 21823740677
noncomputable def c3985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff033103c4c3c00c0cf03fc0cfc
noncomputable def c3985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffcfef0cbc3e33fbffe
noncomputable def c3985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3985tl c3985tr
noncomputable def c3985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3985t⟩
theorem c3985tl_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985tl.values = true := by
  decide +kernel
theorem c3985tr_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985tr.values = true := by
  decide +kernel
theorem c3985t_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3985tl c3985tr (by decide +kernel) c3985tl_closed c3985tr_closed
noncomputable def c3985 : VerifiedNonhalting4 := ⟨c3985M,
  GhostNGram.check_neverHalts c3985M c3985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3985t_closed)⟩
noncomputable def c3986M : Machine 4 := unpackMachine4 21823748677
noncomputable def c3986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc80f20f37c320cc8ffc03c4f3c00c0c3c33f03f1
noncomputable def c3986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcffefff8cfffcf8cfe0fcbff2f0fbcfe
noncomputable def c3986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3986tl c3986tr
noncomputable def c3986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3986t⟩
theorem c3986tl_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986tl.values = true := by
  decide +kernel
theorem c3986tr_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986tr.values = true := by
  decide +kernel
theorem c3986t_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3986tl c3986tr (by decide +kernel) c3986tl_closed c3986tr_closed
noncomputable def c3986 : VerifiedNonhalting4 := ⟨c3986M,
  GhostNGram.check_neverHalts c3986M c3986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3986t_closed)⟩
noncomputable def c3987M : Machine 4 := unpackMachine4 21823772677
noncomputable def c3987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fff3fbc3e33fbffe0ff40f10fc4cfc00c0c3c3ff3c32
noncomputable def c3987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3987t⟩
theorem c3987t_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987t.values = true := by
  decide +kernel
noncomputable def c3987 : VerifiedNonhalting4 := ⟨c3987M,
  GhostNGram.check_neverHalts c3987M c3987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3987t_closed)⟩
noncomputable def c3988M : Machine 4 := unpackMachine4 21823780677
noncomputable def c3988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd0fc7c3d33f4ffcf0c4c3c00c3c3033f00f1
noncomputable def c3988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff33fbcfefff7c32f0fbffe
noncomputable def c3988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3988tl c3988tr
noncomputable def c3988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3988t⟩
theorem c3988tl_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tl.values = true := by
  decide +kernel
theorem c3988tr_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tr.values = true := by
  decide +kernel
theorem c3988t_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3988tl c3988tr (by decide +kernel) c3988tl_closed c3988tr_closed
noncomputable def c3988 : VerifiedNonhalting4 := ⟨c3988M,
  GhostNGram.check_neverHalts c3988M c3988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3988t_closed)⟩
noncomputable def c3989M : Machine 4 := unpackMachine4 21823788677
noncomputable def c3989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33fbcfefffbc320fc43fd3ff003030f0cfc03c7c3e
noncomputable def c3989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3989t⟩
theorem c3989t_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989t.values = true := by
  decide +kernel
noncomputable def c3989 : VerifiedNonhalting4 := ⟨c3989M,
  GhostNGram.check_neverHalts c3989M c3989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3989t_closed)⟩
noncomputable def c3990M : Machine 4 := unpackMachine4 21823796677
noncomputable def c3990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fff3fbc3e33fbffe0ff40f10fc4cfc00c0c3c3ff3c32
noncomputable def c3990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3990t⟩
theorem c3990t_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990t.values = true := by
  decide +kernel
noncomputable def c3990 : VerifiedNonhalting4 := ⟨c3990M,
  GhostNGram.check_neverHalts c3990M c3990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3990t_closed)⟩
noncomputable def c3991M : Machine 4 := unpackMachine4 21823812677
noncomputable def c3991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcfef0f8cfefff83fd03c43f133f00300fc0c3c3ff3c32
noncomputable def c3991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3991t⟩
theorem c3991t_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991t.values = true := by
  decide +kernel
noncomputable def c3991 : VerifiedNonhalting4 := ⟨c3991M,
  GhostNGram.check_neverHalts c3991M c3991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3991t_closed)⟩
noncomputable def c3992M : Machine 4 := unpackMachine4 21823820677
noncomputable def c3992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fff3fbc3e33fbffe0ff40f10fc4cfc00c0c3c3ff3c32
noncomputable def c3992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3992t⟩
theorem c3992t_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992t.values = true := by
  decide +kernel
noncomputable def c3992 : VerifiedNonhalting4 := ⟨c3992M,
  GhostNGram.check_neverHalts c3992M c3992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3992t_closed)⟩
noncomputable def c3993M : Machine 4 := unpackMachine4 21823828677
noncomputable def c3993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcfef0f8cfefffbc320fc43fd3ff003030f0cfc03c43f2
noncomputable def c3993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3993t⟩
theorem c3993t_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993t.values = true := by
  decide +kernel
noncomputable def c3993 : VerifiedNonhalting4 := ⟨c3993M,
  GhostNGram.check_neverHalts c3993M c3993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3993t_closed)⟩
noncomputable def c3994M : Machine 4 := unpackMachine4 23103684677
noncomputable def c3994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c403030f3c32
noncomputable def c3994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3994t⟩
theorem c3994t_closed : every (GhostNGram.checkLocal c3994M c3994S 1) c3994t.values = true := by
  decide +kernel
noncomputable def c3994 : VerifiedNonhalting4 := ⟨c3994M,
  GhostNGram.check_neverHalts c3994M c3994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3994t_closed)⟩
noncomputable def c3995M : Machine 4 := unpackMachine4 24767684677
noncomputable def c3995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffccfef3cbff23ff80f1f0c8c3c00c03303cf3f32
noncomputable def c3995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3995t⟩
theorem c3995t_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995t.values = true := by
  decide +kernel
noncomputable def c3995 : VerifiedNonhalting4 := ⟨c3995M,
  GhostNGram.check_neverHalts c3995M c3995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3995t_closed)⟩
noncomputable def c3996M : Machine 4 := unpackMachine4 25407684677
noncomputable def c3996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffe33fbcfe0fcfc3203c43f133f00300fc0c3c3ff3c3e
noncomputable def c3996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3996t⟩
theorem c3996t_closed : every (GhostNGram.checkLocal c3996M c3996S 1) c3996t.values = true := by
  decide +kernel
noncomputable def c3996 : VerifiedNonhalting4 := ⟨c3996M,
  GhostNGram.check_neverHalts c3996M c3996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3996t_closed)⟩
noncomputable def c3997M : Machine 4 := unpackMachine4 25471684677
noncomputable def c3997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffff8cfef3f83f3f0c80f10fc4cfc00c0c3c3ff3c3e
noncomputable def c3997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3997t⟩
theorem c3997t_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997t.values = true := by
  decide +kernel
noncomputable def c3997 : VerifiedNonhalting4 := ⟨c3997M,
  GhostNGram.check_neverHalts c3997M c3997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3997t_closed)⟩
noncomputable def c3998M : Machine 4 := unpackMachine4 3075068677
noncomputable def c3998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccb00323c0c8033230034030d000c0303c003c40f0d
noncomputable def c3998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c03c303f0c30cf03fc8c0c3003c80cf200fc80cc3
noncomputable def c3998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c3998tl c3998tr
noncomputable def c3998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3998t⟩
theorem c3998tl_closed : every (GhostNGram.checkLocal c3998M c3998S 2) c3998tl.values = true := by
  decide +kernel
theorem c3998tr_closed : every (GhostNGram.checkLocal c3998M c3998S 2) c3998tr.values = true := by
  decide +kernel
theorem c3998t_closed : every (GhostNGram.checkLocal c3998M c3998S 2) c3998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c3998tl c3998tr (by decide +kernel) c3998tl_closed c3998tr_closed
noncomputable def c3998 : VerifiedNonhalting4 := ⟨c3998M,
  GhostNGram.check_neverHalts c3998M c3998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3998t_closed)⟩
noncomputable def c3999M : Machine 4 := unpackMachine4 3779076677
noncomputable def c3999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f3400dc0340cd00c40f100c0c3030f30f1
noncomputable def c3999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c00f033cccf0fcf3f300cc0f3c3ccff3
noncomputable def c3999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3999tl c3999tr
noncomputable def c3999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3999t⟩
theorem c3999tl_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999tl.values = true := by
  decide +kernel
theorem c3999tr_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999tr.values = true := by
  decide +kernel
theorem c3999t_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3999tl c3999tr (by decide +kernel) c3999tl_closed c3999tr_closed
noncomputable def c3999 : VerifiedNonhalting4 := ⟨c3999M,
  GhostNGram.check_neverHalts c3999M c3999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3999t_closed)⟩
noncomputable def c4000M : Machine 4 := unpackMachine4 2563092677
noncomputable def c4000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fcf2333fc3203370cdfccb00d3cf00f13cc003030c033030f330d
noncomputable def c4000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4000t⟩
theorem c4000t_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000t.values = true := by
  decide +kernel
noncomputable def c4000 : VerifiedNonhalting4 := ⟨c4000M,
  GhostNGram.check_neverHalts c4000M c4000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4000t_closed)⟩
noncomputable def c4001M : Machine 4 := unpackMachine4 2819108677
noncomputable def c4001tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3200034c00d003340031000c030300c0f000f1
noncomputable def c4001tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c030f0033c0cc33c0c803320030c000f
noncomputable def c4001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c4001tl c4001tr
noncomputable def c4001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c4001t⟩
theorem c4001tl_closed : every (GhostNGram.checkLocal c4001M c4001S 2) c4001tl.values = true := by
  decide +kernel
theorem c4001tr_closed : every (GhostNGram.checkLocal c4001M c4001S 2) c4001tr.values = true := by
  decide +kernel
theorem c4001t_closed : every (GhostNGram.checkLocal c4001M c4001S 2) c4001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c4001tl c4001tr (by decide +kernel) c4001tl_closed c4001tr_closed
noncomputable def c4001 : VerifiedNonhalting4 := ⟨c4001M,
  GhostNGram.check_neverHalts c4001M c4001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4001t_closed)⟩
noncomputable def c4002M : Machine 4 := unpackMachine4 2947108677
noncomputable def c4002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33700d0c3730d3cf00f100c033030f000d
noncomputable def c4002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c0cf333ff3230cbc323ccbcf2
noncomputable def c4002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4002tl c4002tr
noncomputable def c4002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4002t⟩
theorem c4002tl_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002tl.values = true := by
  decide +kernel
theorem c4002tr_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002tr.values = true := by
  decide +kernel
theorem c4002t_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4002tl c4002tr (by decide +kernel) c4002tl_closed c4002tr_closed
noncomputable def c4002 : VerifiedNonhalting4 := ⟨c4002M,
  GhostNGram.check_neverHalts c4002M c4002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4002t_closed)⟩
noncomputable def c4003M : Machine 4 := unpackMachine4 3011108677
noncomputable def c4003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f3430d003700dcc34f3c0cc4ff000c0cf030f00f1
noncomputable def c4003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc80c3033cf32fccbc3200c8c320ccbcf2
noncomputable def c4003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4003tl c4003tr
noncomputable def c4003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4003t⟩
theorem c4003tl_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tl.values = true := by
  decide +kernel
theorem c4003tr_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tr.values = true := by
  decide +kernel
theorem c4003t_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4003tl c4003tr (by decide +kernel) c4003tl_closed c4003tr_closed
noncomputable def c4003 : VerifiedNonhalting4 := ⟨c4003M,
  GhostNGram.check_neverHalts c4003M c4003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4003t_closed)⟩
noncomputable def c4004M : Machine 4 := unpackMachine4 3075108677
noncomputable def c4004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc830dcc370cd03c400d00c0c3c3cf300d
noncomputable def c4004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c0cf333ff32f0c83323ccbcf2
noncomputable def c4004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4004tl c4004tr
noncomputable def c4004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4004t⟩
theorem c4004tl_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tl.values = true := by
  decide +kernel
theorem c4004tr_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tr.values = true := by
  decide +kernel
theorem c4004t_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4004tl c4004tr (by decide +kernel) c4004tl_closed c4004tr_closed
noncomputable def c4004 : VerifiedNonhalting4 := ⟨c4004M,
  GhostNGram.check_neverHalts c4004M c4004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4004t_closed)⟩
noncomputable def c4005M : Machine 4 := unpackMachine4 3139108677
noncomputable def c4005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc830dcc370cd03c400d00c0c3c3cf300d
noncomputable def c4005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0c3033cccff3c8003f0c8f32fcc8303
noncomputable def c4005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4005tl c4005tr
noncomputable def c4005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4005t⟩
theorem c4005tl_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tl.values = true := by
  decide +kernel
theorem c4005tr_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tr.values = true := by
  decide +kernel
theorem c4005t_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4005tl c4005tr (by decide +kernel) c4005tl_closed c4005tr_closed
noncomputable def c4005 : VerifiedNonhalting4 := ⟨c4005M,
  GhostNGram.check_neverHalts c4005M c4005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4005t_closed)⟩
noncomputable def c4006M : Machine 4 := unpackMachine4 3459108677
noncomputable def c4006tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0f0f33cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c4006tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c340c0d33034030d003c4000d330c4c33133cc4c00d
noncomputable def c4006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c4006tll c4006tlr
noncomputable def c4006trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c323f0c830323c0c80c3230f34cfcd33c34c0cd333340032
noncomputable def c4006trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c00cf0c33c0ccf003cc300f3ccc83f323fcc83c0f
noncomputable def c4006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c4006trl c4006trr
noncomputable def c4006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c4006tl c4006tr
noncomputable def c4006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c4006t⟩
theorem c4006tll_closed : every (GhostNGram.checkLocal c4006M c4006S 2) c4006tll.values = true := by
  decide +kernel
theorem c4006tlr_closed : every (GhostNGram.checkLocal c4006M c4006S 2) c4006tlr.values = true := by
  decide +kernel
theorem c4006tl_closed : every (GhostNGram.checkLocal c4006M c4006S 2) c4006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c4006tll c4006tlr (by decide +kernel) c4006tll_closed c4006tlr_closed
theorem c4006trl_closed : every (GhostNGram.checkLocal c4006M c4006S 2) c4006trl.values = true := by
  decide +kernel
theorem c4006trr_closed : every (GhostNGram.checkLocal c4006M c4006S 2) c4006trr.values = true := by
  decide +kernel
theorem c4006tr_closed : every (GhostNGram.checkLocal c4006M c4006S 2) c4006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c4006trl c4006trr (by decide +kernel) c4006trl_closed c4006trr_closed
theorem c4006t_closed : every (GhostNGram.checkLocal c4006M c4006S 2) c4006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c4006tl c4006tr (by decide +kernel) c4006tl_closed c4006tr_closed
noncomputable def c4006 : VerifiedNonhalting4 := ⟨c4006M,
  GhostNGram.check_neverHalts c4006M c4006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4006t_closed)⟩
noncomputable def c4007M : Machine 4 := unpackMachine4 3715108677
noncomputable def c4007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333c0f3f0c83f20fcf00d00c80f100c0c3c0034c32
noncomputable def c4007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4007t⟩
theorem c4007t_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007t.values = true := by
  decide +kernel
noncomputable def c4007 : VerifiedNonhalting4 := ⟨c4007M,
  GhostNGram.check_neverHalts c4007M c4007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4007t_closed)⟩
noncomputable def c4008M : Machine 4 := unpackMachine4 2691116677
noncomputable def c4008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccfcc0cf03300f0cdf0c8303c0340f1c3c4c3c00c0c30c0c40cd
noncomputable def c4008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4008t⟩
theorem c4008t_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008t.values = true := by
  decide +kernel
noncomputable def c4008 : VerifiedNonhalting4 := ⟨c4008M,
  GhostNGram.check_neverHalts c4008M c4008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4008t_closed)⟩
noncomputable def c4009M : Machine 4 := unpackMachine4 2947116677
noncomputable def c4009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccff0c8003300c00dc034c3c00c003c03c4c32
noncomputable def c4009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4009t⟩
theorem c4009t_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009t.values = true := by
  decide +kernel
noncomputable def c4009 : VerifiedNonhalting4 := ⟨c4009M,
  GhostNGram.check_neverHalts c4009M c4009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4009t_closed)⟩
noncomputable def c4010M : Machine 4 := unpackMachine4 3011116677
noncomputable def c4010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc340f1003700d30f0f3c00c0c303cc0031
noncomputable def c4010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3033c0cccff3c8003c337c32fcc8c03
noncomputable def c4010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4010tl c4010tr
noncomputable def c4010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4010t⟩
theorem c4010tl_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010tl.values = true := by
  decide +kernel
theorem c4010tr_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010tr.values = true := by
  decide +kernel
theorem c4010t_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4010tl c4010tr (by decide +kernel) c4010tl_closed c4010tr_closed
noncomputable def c4010 : VerifiedNonhalting4 := ⟨c4010M,
  GhostNGram.check_neverHalts c4010M c4010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4010t_closed)⟩
noncomputable def c4011M : Machine 4 := unpackMachine4 3139116677
noncomputable def c4011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330d03340f100c4331c034ff030f0f3000c0c3033c0f3c
noncomputable def c4011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf03300c303003fcf2ffcbc320f373cdfcc8003
noncomputable def c4011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4011tl c4011tr
noncomputable def c4011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4011t⟩
theorem c4011tl_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011tl.values = true := by
  decide +kernel
theorem c4011tr_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011tr.values = true := by
  decide +kernel
theorem c4011t_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4011tl c4011tr (by decide +kernel) c4011tl_closed c4011tr_closed
noncomputable def c4011 : VerifiedNonhalting4 := ⟨c4011M,
  GhostNGram.check_neverHalts c4011M c4011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4011t_closed)⟩
noncomputable def c4012M : Machine 4 := unpackMachine4 3267116677
noncomputable def c4012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3230cc30f03c700d00c3c3030f0ccd
noncomputable def c4012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4012t⟩
theorem c4012t_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012t.values = true := by
  decide +kernel
noncomputable def c4012 : VerifiedNonhalting4 := ⟨c4012M,
  GhostNGram.check_neverHalts c4012M c4012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4012t_closed)⟩
noncomputable def c4013M : Machine 4 := unpackMachine4 3331116677
noncomputable def c4013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc3c700d3337c3100c3c3030f00f1
noncomputable def c4013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff0f333f30f30cfc330c3cf0f
noncomputable def c4013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4013tl c4013tr
noncomputable def c4013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4013t⟩
theorem c4013tl_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013tl.values = true := by
  decide +kernel
theorem c4013tr_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013tr.values = true := by
  decide +kernel
theorem c4013t_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4013tl c4013tr (by decide +kernel) c4013tl_closed c4013tr_closed
noncomputable def c4013 : VerifiedNonhalting4 := ⟨c4013M,
  GhostNGram.check_neverHalts c4013M c4013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4013t_closed)⟩
noncomputable def c4014M : Machine 4 := unpackMachine4 3651116677
noncomputable def c4014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf33333cc33fccbcf20ccf0cdcc340cd03c403030f0f3cc037c32
noncomputable def c4014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4014t⟩
theorem c4014t_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014t.values = true := by
  decide +kernel
noncomputable def c4014 : VerifiedNonhalting4 := ⟨c4014M,
  GhostNGram.check_neverHalts c4014M c4014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4014t_closed)⟩
noncomputable def c4015M : Machine 4 := unpackMachine4 2607972677
noncomputable def c4015tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff00c0f3f3f003fc0fff03c3c3f0f0000c330300c3c0f3f0
noncomputable def c4015tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fd00ff40ff1300f7c03dffff3c03103ff03ffc3fff000f1
noncomputable def c4015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c4015tll c4015tlr
noncomputable def c4015trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fe3cffbfffd3c0c8f0fef3ff43ffd0cff4f3fdfcff4fffd
noncomputable def c4015trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff0cf3cf3ff3cffc03c30cf0fff8fffeffff8f0cf
noncomputable def c4015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c4015trl c4015trr
noncomputable def c4015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c4015tl c4015tr
noncomputable def c4015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c4015t⟩
theorem c4015tll_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015tll.values = true := by
  decide +kernel
theorem c4015tlr_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015tlr.values = true := by
  decide +kernel
theorem c4015tl_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c4015tll c4015tlr (by decide +kernel) c4015tll_closed c4015tlr_closed
theorem c4015trl_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015trl.values = true := by
  decide +kernel
theorem c4015trr_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015trr.values = true := by
  decide +kernel
theorem c4015tr_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c4015trl c4015trr (by decide +kernel) c4015trl_closed c4015trr_closed
theorem c4015t_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c4015tl c4015tr (by decide +kernel) c4015tl_closed c4015tr_closed
noncomputable def c4015 : VerifiedNonhalting4 := ⟨c4015M,
  GhostNGram.check_neverHalts c4015M c4015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4015t_closed)⟩
noncomputable def c4016M : Machine 4 := unpackMachine4 2819188677
noncomputable def c4016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf033cccf0fc80f233c83c30ff703d03f40f100c0c3c00f7c32
noncomputable def c4016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4016t⟩
theorem c4016t_closed : every (GhostNGram.checkLocal c4016M c4016S 1) c4016t.values = true := by
  decide +kernel
noncomputable def c4016 : VerifiedNonhalting4 := ⟨c4016M,
  GhostNGram.check_neverHalts c4016M c4016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4016t_closed)⟩
noncomputable def c4017M : Machine 4 := unpackMachine4 2947188677
noncomputable def c4017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff733d03f70fd3cf00f100c033030f303d
noncomputable def c4017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c3333c3cf0fc8ff2fcc8cf2f3cbff2
noncomputable def c4017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4017tl c4017tr
noncomputable def c4017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4017t⟩
theorem c4017tl_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017tl.values = true := by
  decide +kernel
theorem c4017tr_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017tr.values = true := by
  decide +kernel
theorem c4017t_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4017tl c4017tr (by decide +kernel) c4017tl_closed c4017tr_closed
noncomputable def c4017 : VerifiedNonhalting4 := ⟨c4017M,
  GhostNGram.check_neverHalts c4017M c4017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4017t_closed)⟩
noncomputable def c4018M : Machine 4 := unpackMachine4 3011188677
noncomputable def c4018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0cccf33c83fdf0c83f2c0f433103c4ff000c0cf030f00fd
noncomputable def c4018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4018t⟩
theorem c4018t_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018t.values = true := by
  decide +kernel
noncomputable def c4018 : VerifiedNonhalting4 := ⟨c4018M,
  GhostNGram.check_neverHalts c4018M c4018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4018t_closed)⟩
noncomputable def c4019M : Machine 4 := unpackMachine4 3075188677
noncomputable def c4019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fdf0c80fdc3f43fd03c703d00c0c3c3cf333d
noncomputable def c4019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0c30f0cccf0fc8ff2fcc8cf2f3cbff2
noncomputable def c4019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4019tl c4019tr
noncomputable def c4019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4019t⟩
theorem c4019tl_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019tl.values = true := by
  decide +kernel
theorem c4019tr_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019tr.values = true := by
  decide +kernel
theorem c4019t_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4019tl c4019tr (by decide +kernel) c4019tl_closed c4019tr_closed
noncomputable def c4019 : VerifiedNonhalting4 := ⟨c4019M,
  GhostNGram.check_neverHalts c4019M c4019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4019t_closed)⟩
noncomputable def c4020M : Machine 4 := unpackMachine4 3139188677
noncomputable def c4020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fdf0c80fdc3f43fd03c703d00c0c3c3cf333d
noncomputable def c4020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3030f0cccf3fcbff233cbcf20fc8003
noncomputable def c4020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4020tl c4020tr
noncomputable def c4020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4020t⟩
theorem c4020tl_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020tl.values = true := by
  decide +kernel
theorem c4020tr_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020tr.values = true := by
  decide +kernel
theorem c4020t_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4020tl c4020tr (by decide +kernel) c4020tl_closed c4020tr_closed
noncomputable def c4020 : VerifiedNonhalting4 := ⟨c4020M,
  GhostNGram.check_neverHalts c4020M c4020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4020t_closed)⟩
noncomputable def c4021M : Machine 4 := unpackMachine4 3459188677
noncomputable def c4021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3cff233c83f20fcf3fdc3f43fdc0f403030f00f103f7c32
noncomputable def c4021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4021t⟩
theorem c4021t_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021t.values = true := by
  decide +kernel
noncomputable def c4021 : VerifiedNonhalting4 := ⟨c4021M,
  GhostNGram.check_neverHalts c4021M c4021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4021t_closed)⟩
noncomputable def c4022M : Machine 4 := unpackMachine4 3715188677
noncomputable def c4022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333c3cf33c83f20fcc0fd0ff40f100c0c3cc0f7c32
noncomputable def c4022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4022t⟩
theorem c4022t_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022t.values = true := by
  decide +kernel
noncomputable def c4022 : VerifiedNonhalting4 := ⟨c4022M,
  GhostNGram.check_neverHalts c4022M c4022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4022t_closed)⟩
noncomputable def c4023M : Machine 4 := unpackMachine4 2819196677
noncomputable def c4023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdf0c803dc0f40fd00c40f100c0c3030f30f1
noncomputable def c4023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f00f033f0cfcf0cfc3c30ccc30f0c00f
noncomputable def c4023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c4023tl c4023tr
noncomputable def c4023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4023t⟩
theorem c4023tl_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023tl.values = true := by
  decide +kernel
theorem c4023tr_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023tr.values = true := by
  decide +kernel
theorem c4023t_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c4023tl c4023tr (by decide +kernel) c4023tl_closed c4023tr_closed
noncomputable def c4023 : VerifiedNonhalting4 := ⟨c4023M,
  GhostNGram.check_neverHalts c4023M c4023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4023t_closed)⟩
noncomputable def c4024M : Machine 4 := unpackMachine4 2947196677
noncomputable def c4024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdccf40fdc3f4f3c03c4c3c00c03300cf303d
noncomputable def c4024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3c33f0cccf3fcbff2fcc8cf2f3c8cc3
noncomputable def c4024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4024tl c4024tr
noncomputable def c4024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4024t⟩
theorem c4024tl_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024tl.values = true := by
  decide +kernel
theorem c4024tr_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024tr.values = true := by
  decide +kernel
theorem c4024t_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4024tl c4024tr (by decide +kernel) c4024tl_closed c4024tr_closed
noncomputable def c4024 : VerifiedNonhalting4 := ⟨c4024M,
  GhostNGram.check_neverHalts c4024M c4024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4024t_closed)⟩
noncomputable def c4025M : Machine 4 := unpackMachine4 3139196677
noncomputable def c4025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccc30c3f03d00c0c3c03c7c32
noncomputable def c4025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4025t⟩
theorem c4025t_closed : every (GhostNGram.checkLocal c4025M c4025S 1) c4025t.values = true := by
  decide +kernel
noncomputable def c4025 : VerifiedNonhalting4 := ⟨c4025M,
  GhostNGram.check_neverHalts c4025M c4025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4025t_closed)⟩
noncomputable def c4026M : Machine 4 := unpackMachine4 3459196677
noncomputable def c4026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030f00f1
noncomputable def c4026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c4026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4026tl c4026tr
noncomputable def c4026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4026t⟩
theorem c4026tl_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026tl.values = true := by
  decide +kernel
theorem c4026tr_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026tr.values = true := by
  decide +kernel
theorem c4026t_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4026tl c4026tr (by decide +kernel) c4026tl_closed c4026tr_closed
noncomputable def c4026 : VerifiedNonhalting4 := ⟨c4026M,
  GhostNGram.check_neverHalts c4026M c4026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4026t_closed)⟩
noncomputable def c4027M : Machine 4 := unpackMachine4 4239844677
noncomputable def c4027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00ef3c7c32000c0f1c3c4c3c00c3030f0f0cf1
noncomputable def c4027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c4027t⟩
theorem c4027t_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027t.values = true := by
  decide +kernel
noncomputable def c4027 : VerifiedNonhalting4 := ⟨c4027M,
  GhostNGram.check_neverHalts c4027M c4027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4027t_closed)⟩
noncomputable def c4028M : Machine 4 := unpackMachine4 4252644677
noncomputable def c4028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8c32f0c8f323cf00f100c033030f0032
noncomputable def c4028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c0cf333f30e003b00e0c3b0ce
noncomputable def c4028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4028tl c4028tr
noncomputable def c4028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4028t⟩
theorem c4028tl_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028tl.values = true := by
  decide +kernel
theorem c4028tr_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028tr.values = true := by
  decide +kernel
theorem c4028t_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4028tl c4028tr (by decide +kernel) c4028tl_closed c4028tr_closed
noncomputable def c4028 : VerifiedNonhalting4 := ⟨c4028M,
  GhostNGram.check_neverHalts c4028M c4028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4028t_closed)⟩
noncomputable def c4029M : Machine 4 := unpackMachine4 4892644677
noncomputable def c4029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2fccbcf2f0c803230c8f3203c4cfc3ff0c3c00c03f03cf03f1
noncomputable def c4029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf033cccfff3bccecf380f3fc3b30e3c3bc0ec038c0e0c3b0ce
noncomputable def c4029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4029tl c4029tr
noncomputable def c4029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4029t⟩
theorem c4029tl_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029tl.values = true := by
  decide +kernel
theorem c4029tr_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029tr.values = true := by
  decide +kernel
theorem c4029t_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4029tl c4029tr (by decide +kernel) c4029tl_closed c4029tr_closed
noncomputable def c4029 : VerifiedNonhalting4 := ⟨c4029M,
  GhostNGram.check_neverHalts c4029M c4029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4029t_closed)⟩
noncomputable def c4030M : Machine 4 := unpackMachine4 4956644677
noncomputable def c4030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cc0cf303800ec03bc0e30c83f100c8cfc00c0c3c03c7c32
noncomputable def c4030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4030t⟩
theorem c4030t_closed : every (GhostNGram.checkLocal c4030M c4030S 1) c4030t.values = true := by
  decide +kernel
noncomputable def c4030 : VerifiedNonhalting4 := ⟨c4030M,
  GhostNGram.check_neverHalts c4030M c4030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4030t_closed)⟩
noncomputable def c4031M : Machine 4 := unpackMachine4 4255844677
noncomputable def c4031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccfc038003300cc32f0c8c3c00c003c03c400e
noncomputable def c4031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4031t⟩
theorem c4031t_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031t.values = true := by
  decide +kernel
noncomputable def c4031 : VerifiedNonhalting4 := ⟨c4031M,
  GhostNGram.check_neverHalts c4031M c4031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4031t_closed)⟩
noncomputable def c4032M : Machine 4 := unpackMachine4 4895844677
noncomputable def c4032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcb0f20fcbc3200cb03203c80f10ff0ffc03f00300fc0c3c33f03f1
noncomputable def c4032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c30f3c3c00f0fccff3303c0f3ff38c33f338c0ef038cce3f38cf3
noncomputable def c4032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c4032tl c4032tr
noncomputable def c4032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4032t⟩
theorem c4032tl_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032tl.values = true := by
  decide +kernel
theorem c4032tr_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032tr.values = true := by
  decide +kernel
theorem c4032t_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c4032tl c4032tr (by decide +kernel) c4032tl_closed c4032tr_closed
noncomputable def c4032 : VerifiedNonhalting4 := ⟨c4032M,
  GhostNGram.check_neverHalts c4032M c4032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4032t_closed)⟩
noncomputable def c4033M : Machine 4 := unpackMachine4 3878388677
noncomputable def c4033tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f7f0fc003c4c0fd0c0f030fc000c33030fc0c0f0fc
noncomputable def c4033tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cf3fefcff830cffc0f803fe0cfc8c03e3c0f833fe
noncomputable def c4033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c4033tl c4033tr
noncomputable def c4033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c4033t⟩
theorem c4033tl_closed : every (GhostNGram.checkLocal c4033M c4033S 2) c4033tl.values = true := by
  decide +kernel
theorem c4033tr_closed : every (GhostNGram.checkLocal c4033M c4033S 2) c4033tr.values = true := by
  decide +kernel
theorem c4033t_closed : every (GhostNGram.checkLocal c4033M c4033S 2) c4033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c4033tl c4033tr (by decide +kernel) c4033tl_closed c4033tr_closed
noncomputable def c4033 : VerifiedNonhalting4 := ⟨c4033M,
  GhostNGram.check_neverHalts c4033M c4033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4033t_closed)⟩
noncomputable def c4034M : Machine 4 := unpackMachine4 3881508677
noncomputable def c4034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c3c00c3c3030f0c31
noncomputable def c4034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3cfbf3e333c33ef337c32c0fb33e
noncomputable def c4034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4034tl c4034tr
noncomputable def c4034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4034t⟩
theorem c4034tl_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034tl.values = true := by
  decide +kernel
theorem c4034tr_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034tr.values = true := by
  decide +kernel
theorem c4034t_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4034tl c4034tr (by decide +kernel) c4034tl_closed c4034tr_closed
noncomputable def c4034 : VerifiedNonhalting4 := ⟨c4034M,
  GhostNGram.check_neverHalts c4034M c4034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4034t_closed)⟩
noncomputable def c4035M : Machine 4 := unpackMachine4 3881588677
noncomputable def c4035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8ccff0cb03e0ff80f1c3c4c3c00c3c3030c4cfd
noncomputable def c4035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4035t⟩
theorem c4035t_closed : every (GhostNGram.checkLocal c4035M c4035S 1) c4035t.values = true := by
  decide +kernel
noncomputable def c4035 : VerifiedNonhalting4 := ⟨c4035M,
  GhostNGram.check_neverHalts c4035M c4035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4035t_closed)⟩
noncomputable def c4036M : Machine 4 := unpackMachine4 3881596677
noncomputable def c4036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70f130f4c3100c3c3030f00f1
noncomputable def c4036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cccf0f3c0cf00fb03e03fb0cf
noncomputable def c4036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4036tl c4036tr
noncomputable def c4036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4036t⟩
theorem c4036tl_closed : every (GhostNGram.checkLocal c4036M c4036S 1) c4036tl.values = true := by
  decide +kernel
theorem c4036tr_closed : every (GhostNGram.checkLocal c4036M c4036S 1) c4036tr.values = true := by
  decide +kernel
theorem c4036t_closed : every (GhostNGram.checkLocal c4036M c4036S 1) c4036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4036tl c4036tr (by decide +kernel) c4036tl_closed c4036tr_closed
noncomputable def c4036 : VerifiedNonhalting4 := ⟨c4036M,
  GhostNGram.check_neverHalts c4036M c4036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4036t_closed)⟩
noncomputable def c4037M : Machine 4 := unpackMachine4 3894276677
noncomputable def c4037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccfc0fbc3200fbc3e0fc4cfc03c4cf000c00f030f03cd
noncomputable def c4037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4037t⟩
theorem c4037t_closed : every (GhostNGram.checkLocal c4037M c4037S 1) c4037t.values = true := by
  decide +kernel
noncomputable def c4037 : VerifiedNonhalting4 := ⟨c4037M,
  GhostNGram.check_neverHalts c4037M c4037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4037t_closed)⟩
noncomputable def c4038M : Machine 4 := unpackMachine4 3894356677
noncomputable def c4038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc32c0f80f100c0cf030f03fd
noncomputable def c4038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4038t⟩
theorem c4038t_closed : every (GhostNGram.checkLocal c4038M c4038S 1) c4038t.values = true := by
  decide +kernel
noncomputable def c4038 : VerifiedNonhalting4 := ⟨c4038M,
  GhostNGram.check_neverHalts c4038M c4038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4038t_closed)⟩
noncomputable def c4039M : Machine 4 := unpackMachine4 4284644677
noncomputable def c4039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fcbf3233cbcf23cf00f100c033030f3c32
noncomputable def c4039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c3333c3cfc3f83fec0fb33e03fb3fe
noncomputable def c4039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4039tl c4039tr
noncomputable def c4039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4039t⟩
theorem c4039tl_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tl.values = true := by
  decide +kernel
theorem c4039tr_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tr.values = true := by
  decide +kernel
theorem c4039t_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4039tl c4039tr (by decide +kernel) c4039tl_closed c4039tr_closed
noncomputable def c4039 : VerifiedNonhalting4 := ⟨c4039M,
  GhostNGram.check_neverHalts c4039M c4039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4039t_closed)⟩
noncomputable def c4040M : Machine 4 := unpackMachine4 4924644677
noncomputable def c4040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83f1f0c8cf233f0ffc00c03f030f00f1
noncomputable def c4040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffe0fccccff3f83fef0f80fe33f8ffe
noncomputable def c4040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4040tl c4040tr
noncomputable def c4040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4040t⟩
theorem c4040tl_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040tl.values = true := by
  decide +kernel
theorem c4040tr_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040tr.values = true := by
  decide +kernel
theorem c4040t_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4040tl c4040tr (by decide +kernel) c4040tl_closed c4040tr_closed
noncomputable def c4040 : VerifiedNonhalting4 := ⟨c4040M,
  GhostNGram.check_neverHalts c4040M c4040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4040t_closed)⟩
noncomputable def c4041M : Machine 4 := unpackMachine4 4988644677
noncomputable def c4041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fbc3233c83f23ff00f100c0c3c33f03f1
noncomputable def c4041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffff83f3333c3fe03f8cfef3f8ffe
noncomputable def c4041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4041tl c4041tr
noncomputable def c4041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4041t⟩
theorem c4041tl_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041tl.values = true := by
  decide +kernel
theorem c4041tr_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041tr.values = true := by
  decide +kernel
theorem c4041t_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4041tl c4041tr (by decide +kernel) c4041tl_closed c4041tr_closed
noncomputable def c4041 : VerifiedNonhalting4 := ⟨c4041M,
  GhostNGram.check_neverHalts c4041M c4041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4041t_closed)⟩
noncomputable def c4042M : Machine 4 := unpackMachine4 4287844677
noncomputable def c4042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2fcc8cf2f3c8f3c03c4c3c00c03300cf3c32
noncomputable def c4042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3c33f0cccf0ffb3feccf80fec3f8cc3
noncomputable def c4042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4042tl c4042tr
noncomputable def c4042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4042t⟩
theorem c4042tl_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tl.values = true := by
  decide +kernel
theorem c4042tr_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tr.values = true := by
  decide +kernel
theorem c4042t_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4042tl c4042tr (by decide +kernel) c4042tl_closed c4042tr_closed
noncomputable def c4042 : VerifiedNonhalting4 := ⟨c4042M,
  GhostNGram.check_neverHalts c4042M c4042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4042t_closed)⟩
noncomputable def c4043M : Machine 4 := unpackMachine4 4927844677
noncomputable def c4043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fe0fc7c32c0f83fc3ff0c3c00c03f033f00f1
noncomputable def c4043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0fccff3333cffefff83fe33fbcfecff8cf3
noncomputable def c4043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4043tl c4043tr
noncomputable def c4043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4043t⟩
theorem c4043tl_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043tl.values = true := by
  decide +kernel
theorem c4043tr_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043tr.values = true := by
  decide +kernel
theorem c4043t_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4043tl c4043tr (by decide +kernel) c4043tl_closed c4043tr_closed
noncomputable def c4043 : VerifiedNonhalting4 := ⟨c4043M,
  GhostNGram.check_neverHalts c4043M c4043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4043t_closed)⟩
noncomputable def c4044M : Machine 4 := unpackMachine4 5251092677
noncomputable def c4044tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333cf0cc0303c0ccf30330000c0303000cc0c330
noncomputable def c4044tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf1c33c4ccf1f33c700f1fccf00031003c40cf1
noncomputable def c4044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c4044tll c4044tlr
noncomputable def c4044trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300033c3cbf0f20000f00cd3f3c7fcf100334f032
noncomputable def c4044trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf0cf3f33cf3cf3c30cf3003cc0cff033f30cf
noncomputable def c4044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c4044trl c4044trr
noncomputable def c4044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c4044tl c4044tr
noncomputable def c4044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4044t⟩
theorem c4044tll_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tll.values = true := by
  decide +kernel
theorem c4044tlr_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tlr.values = true := by
  decide +kernel
theorem c4044tl_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c4044tll c4044tlr (by decide +kernel) c4044tll_closed c4044tlr_closed
theorem c4044trl_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044trl.values = true := by
  decide +kernel
theorem c4044trr_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044trr.values = true := by
  decide +kernel
theorem c4044tr_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c4044trl c4044trr (by decide +kernel) c4044trl_closed c4044trr_closed
theorem c4044t_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c4044tl c4044tr (by decide +kernel) c4044tl_closed c4044tr_closed
noncomputable def c4044 : VerifiedNonhalting4 := ⟨c4044M,
  GhostNGram.check_neverHalts c4044M c4044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4044t_closed)⟩
noncomputable def c4045M : Machine 4 := unpackMachine4 5251108677
noncomputable def c4045tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd5ab39ce6e356acdd39b8d5aa39ce6e356aba739b8d5aa000e6e356a80739b8000000006034828000180000a000163356a8dd39b8
noncomputable def c4045tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x356acdd89e0d5ab39ba78356ae26e9e0d5aa376278356a8e6e9e0d5aaec4e6e356ae3139b8d5aa01ba78356aba6e9e0
noncomputable def c4045tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3670823877048) c4045tlll c4045tllr
noncomputable def c4045tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21ab3a7375586ac374dd561ab4dd375586ac39cdd559a40003715d5ab8c627819a400002810000000ca061ab0073755
noncomputable def c4045tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21ab0dd8ae186ace9bab861ab4e6eae186ad89bab861ab006eae186ad89cdd561ab3b1375586ad8c4dd561ab0e6eae1
noncomputable def c4045tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2313727457109) c4045tlrl c4045tlrr
noncomputable def c4045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3670782609888) c4045tll c4045tlr
noncomputable def c4045trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5f0dd8c75043d39bb1d410f626ec75003c37631d410f0e6ec7586acec62b861ab6318ae12b3c01bb1d410f3a6ec75
noncomputable def c4045trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10d4e6eeda00018c63a8810d0e6eeda0434e9bbb680558000382017d37631d40043b18c7500118c631d4acd006eea2
noncomputable def c4045trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4108160117) c4045trll c4045trlr
noncomputable def c4045trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800762f00018c7500c000631d8170158000347c002bb18efa01583763be80084dd8efa0000ec63be8acd0000403
noncomputable def c4045trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x86318d7701583777dac0084dddf6b0020ec635dc10d3b18b630000ec77d0c10d0dd8b6304353762d8c10d6318b63
noncomputable def c4045trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733077299) c4045trrl c4045trrr
noncomputable def c4045tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72312352474) c4045trl c4045trr
noncomputable def c4045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2313726823137) c4045tl c4045tr
noncomputable def c4045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xc630ec626ec0dd8c626ec4f139ce7374e639ce6e98dd300e789ba7373a6e1cdc01b80018000), (unpackWindows 8 3 5 0x434566a1ab00100158cd200028000), c4045t⟩
theorem c4045tlll_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tlll.values = true := by
  decide +kernel
theorem c4045tllr_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tllr.values = true := by
  decide +kernel
theorem c4045tll_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3670823877048) c4045tlll c4045tllr (by decide +kernel) c4045tlll_closed c4045tllr_closed
theorem c4045tlrl_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tlrl.values = true := by
  decide +kernel
theorem c4045tlrr_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tlrr.values = true := by
  decide +kernel
theorem c4045tlr_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2313727457109) c4045tlrl c4045tlrr (by decide +kernel) c4045tlrl_closed c4045tlrr_closed
theorem c4045tl_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3670782609888) c4045tll c4045tlr (by decide +kernel) c4045tll_closed c4045tlr_closed
theorem c4045trll_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045trll.values = true := by
  decide +kernel
theorem c4045trlr_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045trlr.values = true := by
  decide +kernel
theorem c4045trl_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4108160117) c4045trll c4045trlr (by decide +kernel) c4045trll_closed c4045trlr_closed
theorem c4045trrl_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045trrl.values = true := by
  decide +kernel
theorem c4045trrr_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045trrr.values = true := by
  decide +kernel
theorem c4045trr_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733077299) c4045trrl c4045trrr (by decide +kernel) c4045trrl_closed c4045trrr_closed
theorem c4045tr_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72312352474) c4045trl c4045trr (by decide +kernel) c4045trl_closed c4045trr_closed
theorem c4045t_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2313726823137) c4045tl c4045tr (by decide +kernel) c4045tl_closed c4045tr_closed
noncomputable def c4045 : VerifiedNonhalting4 := ⟨c4045M,
  GhostNGram.check_neverHalts c4045M c4045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4045t_closed)⟩
noncomputable def c4046M : Machine 4 := unpackMachine4 5251116677
noncomputable def c4046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf3c0f00f0c0fc32000f30303340f1c3c4c3c00c0c3000c70cd
noncomputable def c4046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4046t⟩
theorem c4046t_closed : every (GhostNGram.checkLocal c4046M c4046S 1) c4046t.values = true := by
  decide +kernel
noncomputable def c4046 : VerifiedNonhalting4 := ⟨c4046M,
  GhostNGram.check_neverHalts c4046M c4046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4046t_closed)⟩
noncomputable def c4047M : Machine 4 := unpackMachine4 5251188677
noncomputable def c4047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f2c3f43fdcff40f1c3c4c3c00c0c3000c40fd
noncomputable def c4047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033cccfcf0cfc33fc80030f0c00f
noncomputable def c4047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4047tl c4047tr
noncomputable def c4047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c4047t⟩
theorem c4047tl_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047tl.values = true := by
  decide +kernel
theorem c4047tr_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047tr.values = true := by
  decide +kernel
theorem c4047t_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4047tl c4047tr (by decide +kernel) c4047tl_closed c4047tr_closed
noncomputable def c4047 : VerifiedNonhalting4 := ⟨c4047M,
  GhostNGram.check_neverHalts c4047M c4047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4047t_closed)⟩
noncomputable def c4048M : Machine 4 := unpackMachine4 5251196677
noncomputable def c4048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf3f0f00f0f0fc32000f3c303f40f1c3c4c3c00c0c3000c70fd
noncomputable def c4048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4048t⟩
theorem c4048t_closed : every (GhostNGram.checkLocal c4048M c4048S 1) c4048t.values = true := by
  decide +kernel
noncomputable def c4048 : VerifiedNonhalting4 := ⟨c4048M,
  GhostNGram.check_neverHalts c4048M c4048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4048t_closed)⟩
noncomputable def c4049M : Machine 4 := unpackMachine4 5334244677
noncomputable def c4049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7c3c00c303030f00f1
noncomputable def c4049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c0c3f0c800e000f0c3
noncomputable def c4049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4049tl c4049tr
noncomputable def c4049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c4049t⟩
theorem c4049tl_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049tl.values = true := by
  decide +kernel
theorem c4049tr_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049tr.values = true := by
  decide +kernel
theorem c4049t_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4049tl c4049tr (by decide +kernel) c4049tl_closed c4049tr_closed
noncomputable def c4049 : VerifiedNonhalting4 := ⟨c4049M,
  GhostNGram.check_neverHalts c4049M c4049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4049t_closed)⟩
noncomputable def c4050M : Machine 4 := unpackMachine4 5366244677
noncomputable def c4050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f130f0cfc00c00f0c3c3cfc
noncomputable def c4050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f0c3c03cccff0f800300cbc3200f80c3
noncomputable def c4050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4050tl c4050tr
noncomputable def c4050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4050t⟩
theorem c4050tl_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050tl.values = true := by
  decide +kernel
theorem c4050tr_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050tr.values = true := by
  decide +kernel
theorem c4050t_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4050tl c4050tr (by decide +kernel) c4050tl_closed c4050tr_closed
noncomputable def c4050 : VerifiedNonhalting4 := ⟨c4050M,
  GhostNGram.check_neverHalts c4050M c4050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4050t_closed)⟩
noncomputable def c4051M : Machine 4 := unpackMachine4 5507044677
noncomputable def c4051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c003f3c7c32c03c0f1c3c4c3c00c3030f0f0cf1
noncomputable def c4051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c4051t⟩
theorem c4051t_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051t.values = true := by
  decide +kernel
noncomputable def c4051 : VerifiedNonhalting4 := ⟨c4051M,
  GhostNGram.check_neverHalts c4051M c4051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4051t_closed)⟩
noncomputable def c4052M : Machine 4 := unpackMachine4 5571092677
noncomputable def c4052tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333c3fc0c3cf0f0f30fcc033000c0c30ccc0cf0
noncomputable def c4052tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd33c7cf1033733103c7031fcf00310cc70f1
noncomputable def c4052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c4052tll c4052tlr
noncomputable def c4052trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c3ffc80030c0ccf2f3cbc320f373cdfcc8ff2
noncomputable def c4052trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfc03c30fcc3cccf
noncomputable def c4052tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c4052trl c4052trr
noncomputable def c4052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4052tl c4052tr
noncomputable def c4052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c4052t⟩
theorem c4052tll_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052tll.values = true := by
  decide +kernel
theorem c4052tlr_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052tlr.values = true := by
  decide +kernel
theorem c4052tl_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c4052tll c4052tlr (by decide +kernel) c4052tll_closed c4052tlr_closed
theorem c4052trl_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052trl.values = true := by
  decide +kernel
theorem c4052trr_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052trr.values = true := by
  decide +kernel
theorem c4052tr_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c4052trl c4052trr (by decide +kernel) c4052trl_closed c4052trr_closed
theorem c4052t_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4052tl c4052tr (by decide +kernel) c4052tl_closed c4052tr_closed
noncomputable def c4052 : VerifiedNonhalting4 := ⟨c4052M,
  GhostNGram.check_neverHalts c4052M c4052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4052t_closed)⟩
noncomputable def c4053M : Machine 4 := unpackMachine4 5571108677
noncomputable def c4053tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd00f340f31300c40331003c433f00ffc030f0000c330300f3c0303c
noncomputable def c4053tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0333c030f03f0cc00f03c3c00c30330c0f323c0c83332c000c03c3
noncomputable def c4053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c4053tl c4053tr
noncomputable def c4053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c4053t⟩
theorem c4053tl_closed : every (GhostNGram.checkLocal c4053M c4053S 2) c4053tl.values = true := by
  decide +kernel
theorem c4053tr_closed : every (GhostNGram.checkLocal c4053M c4053S 2) c4053tr.values = true := by
  decide +kernel
theorem c4053t_closed : every (GhostNGram.checkLocal c4053M c4053S 2) c4053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c4053tl c4053tr (by decide +kernel) c4053tl_closed c4053tr_closed
noncomputable def c4053 : VerifiedNonhalting4 := ⟨c4053M,
  GhostNGram.check_neverHalts c4053M c4053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4053t_closed)⟩
noncomputable def c4054M : Machine 4 := unpackMachine4 5571188677
noncomputable def c4054tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd03ff400f1300c40f31003f43ff00c0f33030000c030300cfc00031
noncomputable def c4054tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf3003c00cf0c33f000303f0c0ff200fc833f20000c000f
noncomputable def c4054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c4054tl c4054tr
noncomputable def c4054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4054t⟩
theorem c4054tl_closed : every (GhostNGram.checkLocal c4054M c4054S 2) c4054tl.values = true := by
  decide +kernel
theorem c4054tr_closed : every (GhostNGram.checkLocal c4054M c4054S 2) c4054tr.values = true := by
  decide +kernel
theorem c4054t_closed : every (GhostNGram.checkLocal c4054M c4054S 2) c4054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c4054tl c4054tr (by decide +kernel) c4054tl_closed c4054tr_closed
noncomputable def c4054 : VerifiedNonhalting4 := ⟨c4054M,
  GhostNGram.check_neverHalts c4054M c4054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4054t_closed)⟩
noncomputable def c4055M : Machine 4 := unpackMachine4 5641444677
noncomputable def c4055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c830e3cc8332cccbf32c0cb0f100c8f3c00c0c3c03c7c32
noncomputable def c4055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c0cf0c3f30fc33ccc3003c0c3000c303c30f00f
noncomputable def c4055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c4055tl c4055tr
noncomputable def c4055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c4055t⟩
theorem c4055tl_closed : every (GhostNGram.checkLocal c4055M c4055S 1) c4055tl.values = true := by
  decide +kernel
theorem c4055tr_closed : every (GhostNGram.checkLocal c4055M c4055S 1) c4055tr.values = true := by
  decide +kernel
theorem c4055t_closed : every (GhostNGram.checkLocal c4055M c4055S 1) c4055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c4055tl c4055tr (by decide +kernel) c4055tl_closed c4055tr_closed
noncomputable def c4055 : VerifiedNonhalting4 := ⟨c4055M,
  GhostNGram.check_neverHalts c4055M c4055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4055t_closed)⟩
noncomputable def c4056M : Machine 4 := unpackMachine4 5654244677
noncomputable def c4056tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc8030e330c8fc3230cc800f1300c8303c000c00c300f0f0f032
noncomputable def c4056tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc00f3303cc30f0c30f0cc3c300f0303c030c3cc3
noncomputable def c4056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c4056tl c4056tr
noncomputable def c4056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c4056t⟩
theorem c4056tl_closed : every (GhostNGram.checkLocal c4056M c4056S 2) c4056tl.values = true := by
  decide +kernel
theorem c4056tr_closed : every (GhostNGram.checkLocal c4056M c4056S 2) c4056tr.values = true := by
  decide +kernel
theorem c4056t_closed : every (GhostNGram.checkLocal c4056M c4056S 2) c4056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c4056tl c4056tr (by decide +kernel) c4056tl_closed c4056tr_closed
noncomputable def c4056 : VerifiedNonhalting4 := ⟨c4056M,
  GhostNGram.check_neverHalts c4056M c4056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4056t_closed)⟩
noncomputable def c4057M : Machine 4 := unpackMachine4 5673444677
noncomputable def c4057tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4f3c00c0c3cf0f3f3c
noncomputable def c4057tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfbf32f3cb332c0cbc320cc8f32
noncomputable def c4057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4057tll c4057tlr
noncomputable def c4057trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30ccc3f30c3033cfbf3e000c0c3
noncomputable def c4057trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3f0cf0c3f30f033cccf
noncomputable def c4057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c4057trl c4057trr
noncomputable def c4057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c4057tl c4057tr
noncomputable def c4057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c4057t⟩
theorem c4057tll_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tll.values = true := by
  decide +kernel
theorem c4057tlr_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tlr.values = true := by
  decide +kernel
theorem c4057tl_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4057tll c4057tlr (by decide +kernel) c4057tll_closed c4057tlr_closed
theorem c4057trl_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057trl.values = true := by
  decide +kernel
theorem c4057trr_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057trr.values = true := by
  decide +kernel
theorem c4057tr_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c4057trl c4057trr (by decide +kernel) c4057trl_closed c4057trr_closed
theorem c4057t_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c4057tl c4057tr (by decide +kernel) c4057tl_closed c4057tr_closed
noncomputable def c4057 : VerifiedNonhalting4 := ⟨c4057M,
  GhostNGram.check_neverHalts c4057M c4057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4057t_closed)⟩
noncomputable def c4058M : Machine 4 := unpackMachine4 5686244677
noncomputable def c4058t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c30c33003cf33e3c0f8033ec000cc032003c403f10c3f00030033c0303c0f3f0f032
noncomputable def c4058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c4058t⟩
theorem c4058t_closed : every (GhostNGram.checkLocal c4058M c4058S 2) c4058t.values = true := by
  decide +kernel
noncomputable def c4058 : VerifiedNonhalting4 := ⟨c4058M,
  GhostNGram.check_neverHalts c4058M c4058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4058t_closed)⟩
noncomputable def c4059M : Machine 4 := unpackMachine4 5689444677
noncomputable def c4059tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8df1e58002e37cdb2000083a0e0800070e838200018df0e0800000032810001be3ca04002a37cabc00000000600002800058c000b8df2af00558000382
noncomputable def c4059tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1be1d00c0006f9b817016bbc6efc8ac900004030000741d00cac96378dca016a046efc8ac92378dca2b2400637280082378dca00218de372805a831bbf2
noncomputable def c4059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085485514) c4059tll c4059tlr
noncomputable def c4059trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x159bc6e57d9290000c63000b8ddd95c056011b95f01580c6e57c056031be4b0159bc6f92c002811be3364a4000308c002800762f0001bc6f90c002a377657
noncomputable def c4059trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x109031bc730425bc6f1cc008237c96f00218df25bc109011bc732b2400625bcac9237896f64a40c6f18d9296f1bc632b2400225bcac9637896f
noncomputable def c4059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728993934435) c4059trl c4059trr
noncomputable def c4059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085451551) c4059tl c4059tr
noncomputable def c4059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x31be237cde360c6c08de37846f0006387420e80011be1ce838000), (unpackWindows 5 3 5 0x1592002002b00028000), c4059t⟩
theorem c4059tll_closed : every (GhostNGram.checkLocal c4059M c4059S 2) c4059tll.values = true := by
  decide +kernel
theorem c4059tlr_closed : every (GhostNGram.checkLocal c4059M c4059S 2) c4059tlr.values = true := by
  decide +kernel
theorem c4059tl_closed : every (GhostNGram.checkLocal c4059M c4059S 2) c4059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085485514) c4059tll c4059tlr (by decide +kernel) c4059tll_closed c4059tlr_closed
theorem c4059trl_closed : every (GhostNGram.checkLocal c4059M c4059S 2) c4059trl.values = true := by
  decide +kernel
theorem c4059trr_closed : every (GhostNGram.checkLocal c4059M c4059S 2) c4059trr.values = true := by
  decide +kernel
theorem c4059tr_closed : every (GhostNGram.checkLocal c4059M c4059S 2) c4059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728993934435) c4059trl c4059trr (by decide +kernel) c4059trl_closed c4059trr_closed
theorem c4059t_closed : every (GhostNGram.checkLocal c4059M c4059S 2) c4059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085451551) c4059tl c4059tr (by decide +kernel) c4059tl_closed c4059tr_closed
noncomputable def c4059 : VerifiedNonhalting4 := ⟨c4059M,
  GhostNGram.check_neverHalts c4059M c4059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4059t_closed)⟩
noncomputable def c4060M : Machine 4 := unpackMachine4 5827092677
noncomputable def c4060tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333cf0cc0303c0ccf30330000c0303000cc0c330
noncomputable def c4060tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf1333c7ccf10f3c40cf1fccf000f1c03c70cf1
noncomputable def c4060tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c4060tll c4060tlr
noncomputable def c4060trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000ffc3c80033c00ccf032ff3c400cdc0334f0f2
noncomputable def c4060trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c4060tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c4060trl c4060trr
noncomputable def c4060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c4060tl c4060tr
noncomputable def c4060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4060t⟩
theorem c4060tll_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060tll.values = true := by
  decide +kernel
theorem c4060tlr_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060tlr.values = true := by
  decide +kernel
theorem c4060tl_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c4060tll c4060tlr (by decide +kernel) c4060tll_closed c4060tlr_closed
theorem c4060trl_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060trl.values = true := by
  decide +kernel
theorem c4060trr_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060trr.values = true := by
  decide +kernel
theorem c4060tr_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c4060trl c4060trr (by decide +kernel) c4060trl_closed c4060trr_closed
theorem c4060t_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c4060tl c4060tr (by decide +kernel) c4060tl_closed c4060tr_closed
noncomputable def c4060 : VerifiedNonhalting4 := ⟨c4060M,
  GhostNGram.check_neverHalts c4060M c4060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4060t_closed)⟩
noncomputable def c4061M : Machine 4 := unpackMachine4 5827108677
noncomputable def c4061tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f13ccf3f33c003c4333c000c030300c0f3333c
noncomputable def c4061tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0cc8f0f2fc3cb0332c0334f03200cc8c332
noncomputable def c4061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c4061tll c4061tlr
noncomputable def c4061trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000fcf3ccfcf3ff3cfccf3033cf0cf3333cc3cf3
noncomputable def c4061trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c4061tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c4061trl c4061trr
noncomputable def c4061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c4061tl c4061tr
noncomputable def c4061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4061t⟩
theorem c4061tll_closed : every (GhostNGram.checkLocal c4061M c4061S 2) c4061tll.values = true := by
  decide +kernel
theorem c4061tlr_closed : every (GhostNGram.checkLocal c4061M c4061S 2) c4061tlr.values = true := by
  decide +kernel
theorem c4061tl_closed : every (GhostNGram.checkLocal c4061M c4061S 2) c4061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c4061tll c4061tlr (by decide +kernel) c4061tll_closed c4061tlr_closed
theorem c4061trl_closed : every (GhostNGram.checkLocal c4061M c4061S 2) c4061trl.values = true := by
  decide +kernel
theorem c4061trr_closed : every (GhostNGram.checkLocal c4061M c4061S 2) c4061trr.values = true := by
  decide +kernel
theorem c4061tr_closed : every (GhostNGram.checkLocal c4061M c4061S 2) c4061tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c4061trl c4061trr (by decide +kernel) c4061trl_closed c4061trr_closed
theorem c4061t_closed : every (GhostNGram.checkLocal c4061M c4061S 2) c4061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c4061tl c4061tr (by decide +kernel) c4061tl_closed c4061tr_closed
noncomputable def c4061 : VerifiedNonhalting4 := ⟨c4061M,
  GhostNGram.check_neverHalts c4061M c4061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4061t_closed)⟩
noncomputable def c4062M : Machine 4 := unpackMachine4 5891092677
noncomputable def c4062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30c40f1c3c433c00c3c3030f333c
noncomputable def c4062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cccf0f3f00f33c8033003c0cf
noncomputable def c4062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4062tl c4062tr
noncomputable def c4062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4062t⟩
theorem c4062tl_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062tl.values = true := by
  decide +kernel
theorem c4062tr_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062tr.values = true := by
  decide +kernel
theorem c4062t_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4062tl c4062tr (by decide +kernel) c4062tl_closed c4062tr_closed
noncomputable def c4062 : VerifiedNonhalting4 := ⟨c4062M,
  GhostNGram.check_neverHalts c4062M c4062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4062t_closed)⟩
noncomputable def c4063M : Machine 4 := unpackMachine4 5891116677
noncomputable def c4063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c30fcc3c00f00cc0f3c03cccdc3c4c0d30c4030f0c0c3c03c7c32
noncomputable def c4063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4063t⟩
theorem c4063t_closed : every (GhostNGram.checkLocal c4063M c4063S 1) c4063t.values = true := by
  decide +kernel
noncomputable def c4063 : VerifiedNonhalting4 := ⟨c4063M,
  GhostNGram.check_neverHalts c4063M c4063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4063t_closed)⟩
noncomputable def c4064M : Machine 4 := unpackMachine4 5891196677
noncomputable def c4064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf333c3cfc03c033003c0cf33f40f1c3c4c3c00c3c3030c7c32
noncomputable def c4064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4064t⟩
theorem c4064t_closed : every (GhostNGram.checkLocal c4064M c4064S 1) c4064t.values = true := by
  decide +kernel
noncomputable def c4064 : VerifiedNonhalting4 := ⟨c4064M,
  GhostNGram.check_neverHalts c4064M c4064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4064t_closed)⟩
noncomputable def c4065M : Machine 4 := unpackMachine4 6150244677
noncomputable def c4065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4cfcf3f00f1c3c0c3c00c303003c3c3c
noncomputable def c4065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c033c03cccfffc7c320fc73f13fc7c0e
noncomputable def c4065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4065tl c4065tr
noncomputable def c4065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4065t⟩
theorem c4065tl_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065tl.values = true := by
  decide +kernel
theorem c4065tr_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065tr.values = true := by
  decide +kernel
theorem c4065t_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4065tl c4065tr (by decide +kernel) c4065tl_closed c4065tr_closed
noncomputable def c4065 : VerifiedNonhalting4 := ⟨c4065M,
  GhostNGram.check_neverHalts c4065M c4065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4065t_closed)⟩
noncomputable def c4066M : Machine 4 := unpackMachine4 6166244677
noncomputable def c4066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c4c3c00c00f0c3c3c3c
noncomputable def c4066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333fc32cfc4ff1ffc7c0e
noncomputable def c4066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4066tl c4066tr
noncomputable def c4066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4066t⟩
theorem c4066tl_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066tl.values = true := by
  decide +kernel
theorem c4066tr_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066tr.values = true := by
  decide +kernel
theorem c4066t_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4066tl c4066tr (by decide +kernel) c4066tl_closed c4066tr_closed
noncomputable def c4066 : VerifiedNonhalting4 := ⟨c4066M,
  GhostNGram.check_neverHalts c4066M c4066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4066t_closed)⟩
noncomputable def c4067M : Machine 4 := unpackMachine4 6172644677
noncomputable def c4067tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc3cff03c3c3c3f0fcfc00fc0c3f0000c0c0f0333c0303c
noncomputable def c4067tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c038f33200038300e000c8f0320cfc40ff10ffc4fc32
noncomputable def c4067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4067tll c4067tlr
noncomputable def c4067trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcceff33bf30e3c33bf0ceff038330e030383c0e3f038f30e
noncomputable def c4067trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33ccc0f30c3c30cfc03cf0cf3c30cf0333003ccc00f
noncomputable def c4067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c4067trl c4067trr
noncomputable def c4067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c4067tl c4067tr
noncomputable def c4067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c4067t⟩
theorem c4067tll_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067tll.values = true := by
  decide +kernel
theorem c4067tlr_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067tlr.values = true := by
  decide +kernel
theorem c4067tl_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4067tll c4067tlr (by decide +kernel) c4067tll_closed c4067tlr_closed
theorem c4067trl_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067trl.values = true := by
  decide +kernel
theorem c4067trr_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067trr.values = true := by
  decide +kernel
theorem c4067tr_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c4067trl c4067trr (by decide +kernel) c4067trl_closed c4067trr_closed
theorem c4067t_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c4067tl c4067tr (by decide +kernel) c4067tl_closed c4067tr_closed
noncomputable def c4067 : VerifiedNonhalting4 := ⟨c4067M,
  GhostNGram.check_neverHalts c4067M c4067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4067t_closed)⟩
noncomputable def c4068M : Machine 4 := unpackMachine4 6188644677
noncomputable def c4068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f00f1c3c4c3c00c00f0c3c0cfc
noncomputable def c4068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fc3e3fc7ff1f0c8033
noncomputable def c4068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4068tl c4068tr
noncomputable def c4068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4068t⟩
theorem c4068tl_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068tl.values = true := by
  decide +kernel
theorem c4068tr_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068tr.values = true := by
  decide +kernel
theorem c4068t_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4068tl c4068tr (by decide +kernel) c4068tl_closed c4068tr_closed
noncomputable def c4068 : VerifiedNonhalting4 := ⟨c4068M,
  GhostNGram.check_neverHalts c4068M c4068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4068t_closed)⟩
noncomputable def c4069M : Machine 4 := unpackMachine4 6191844677
noncomputable def c4069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f00f1c3c4c3c00c00f0c3c0cfc
noncomputable def c4069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cf00f333fc3e3fc7ff1f0c8033
noncomputable def c4069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4069tl c4069tr
noncomputable def c4069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4069t⟩
theorem c4069tl_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069tl.values = true := by
  decide +kernel
theorem c4069tr_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069tr.values = true := by
  decide +kernel
theorem c4069t_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4069tl c4069tr (by decide +kernel) c4069tl_closed c4069tr_closed
noncomputable def c4069 : VerifiedNonhalting4 := ⟨c4069M,
  GhostNGram.check_neverHalts c4069M c4069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4069t_closed)⟩
noncomputable def c4070M : Machine 4 := unpackMachine4 6198244677
noncomputable def c4070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f00f1c3c4c3c00c00f0c3c0cfc
noncomputable def c4070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fc3e3fc7ff1f0c8033
noncomputable def c4070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4070tl c4070tr
noncomputable def c4070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4070t⟩
theorem c4070tl_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070tl.values = true := by
  decide +kernel
theorem c4070tr_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070tr.values = true := by
  decide +kernel
theorem c4070t_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4070tl c4070tr (by decide +kernel) c4070tl_closed c4070tr_closed
noncomputable def c4070 : VerifiedNonhalting4 := ⟨c4070M,
  GhostNGram.check_neverHalts c4070M c4070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4070t_closed)⟩
noncomputable def c4071M : Machine 4 := unpackMachine4 6204644677
noncomputable def c4071tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff13c0c83ffc003c433f10c0f0f0fc000c0c0f003fc033fc
noncomputable def c4071tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f0c33cfffec00cc0ff33cff80ffefc0f8f0fe0cff83ffe
noncomputable def c4071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c4071tl c4071tr
noncomputable def c4071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c4071t⟩
theorem c4071tl_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071tl.values = true := by
  decide +kernel
theorem c4071tr_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071tr.values = true := by
  decide +kernel
theorem c4071t_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c4071tl c4071tr (by decide +kernel) c4071tl_closed c4071tr_closed
noncomputable def c4071 : VerifiedNonhalting4 := ⟨c4071M,
  GhostNGram.check_neverHalts c4071M c4071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4071t_closed)⟩
noncomputable def c4072M : Machine 4 := unpackMachine4 6207844677
noncomputable def c4072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f00f1c3c4c3c00c00f0c3c0cfc
noncomputable def c4072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fc3e3fc7ff1f0c8033
noncomputable def c4072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4072tl c4072tr
noncomputable def c4072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4072t⟩
theorem c4072tl_closed : every (GhostNGram.checkLocal c4072M c4072S 1) c4072tl.values = true := by
  decide +kernel
theorem c4072tr_closed : every (GhostNGram.checkLocal c4072M c4072S 1) c4072tr.values = true := by
  decide +kernel
theorem c4072t_closed : every (GhostNGram.checkLocal c4072M c4072S 1) c4072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4072tl c4072tr (by decide +kernel) c4072tl_closed c4072tr_closed
noncomputable def c4072 : VerifiedNonhalting4 := ⟨c4072M,
  GhostNGram.check_neverHalts c4072M c4072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4072t_closed)⟩
noncomputable def c4073M : Machine 4 := unpackMachine4 6294244677
noncomputable def c4073tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x560009cca0157bceeae80006f3bcc2000bbcef2c80006f2938200009cedc58055a73baba01560000e0800000032810001b70ca04002800058c00000000600000676e180000b9db963000024e9382
noncomputable def c4073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x158000247e5690000b2700019de520c0001d274830001949d20c00067798172b24000120c1096f3bcda95a5bcef36a569273bcda2b249cef368109273bcda2b25bcef36ad2b0000483
noncomputable def c4073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2570806402266) c4073tll c4073tlr
noncomputable def c4073trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x64ac002659e12b000996701589cee55e12b6779dcbb4ad9de772c0566f3b95700219de772ed2b0139dcb01599de772d92b0139dcb000b9dd58bc0028139db384ac04e772d92b6779dcb
noncomputable def c4073trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4259de6dbe5696779b6f95a404e6dbcac90139b6f042404e6dbcac96779b6f84adbcee59c0086f3b96764adbcee59e12b273b96700209cee59d92b273b967b4ac9cee59ed2b6f3b967
noncomputable def c4073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103919216999) c4073trl c4073trr
noncomputable def c4073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671118895) c4073tl c4073tr
noncomputable def c4073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bced39de77902739dbb794a4e90013949ce938000), (unpackWindows 10 3 5 0x2d2b425664ad2b481091592002002b00028000), c4073t⟩
theorem c4073tll_closed : every (GhostNGram.checkLocal c4073M c4073S 2) c4073tll.values = true := by
  decide +kernel
theorem c4073tlr_closed : every (GhostNGram.checkLocal c4073M c4073S 2) c4073tlr.values = true := by
  decide +kernel
theorem c4073tl_closed : every (GhostNGram.checkLocal c4073M c4073S 2) c4073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2570806402266) c4073tll c4073tlr (by decide +kernel) c4073tll_closed c4073tlr_closed
theorem c4073trl_closed : every (GhostNGram.checkLocal c4073M c4073S 2) c4073trl.values = true := by
  decide +kernel
theorem c4073trr_closed : every (GhostNGram.checkLocal c4073M c4073S 2) c4073trr.values = true := by
  decide +kernel
theorem c4073tr_closed : every (GhostNGram.checkLocal c4073M c4073S 2) c4073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103919216999) c4073trl c4073trr (by decide +kernel) c4073trl_closed c4073trr_closed
theorem c4073t_closed : every (GhostNGram.checkLocal c4073M c4073S 2) c4073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671118895) c4073tl c4073tr (by decide +kernel) c4073tl_closed c4073tr_closed
noncomputable def c4073 : VerifiedNonhalting4 := ⟨c4073M,
  GhostNGram.check_neverHalts c4073M c4073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4073t_closed)⟩
noncomputable def c4074M : Machine 4 := unpackMachine4 6310244677
noncomputable def c4074tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fefc3f8c0f23c0cbf032f03c8f3fcfcff3f03c000c0303c0cff000f1
noncomputable def c4074tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf3003fc00f0c33c33f33cfcffffe0fff8fffec00cff3f3
noncomputable def c4074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c4074tl c4074tr
noncomputable def c4074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c4074t⟩
theorem c4074tl_closed : every (GhostNGram.checkLocal c4074M c4074S 2) c4074tl.values = true := by
  decide +kernel
theorem c4074tr_closed : every (GhostNGram.checkLocal c4074M c4074S 2) c4074tr.values = true := by
  decide +kernel
theorem c4074t_closed : every (GhostNGram.checkLocal c4074M c4074S 2) c4074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c4074tl c4074tr (by decide +kernel) c4074tl_closed c4074tr_closed
noncomputable def c4074 : VerifiedNonhalting4 := ⟨c4074M,
  GhostNGram.check_neverHalts c4074M c4074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4074t_closed)⟩
noncomputable def c4075M : Machine 4 := unpackMachine4 6326244677
noncomputable def c4075tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c800f103fc433fc000c00ff00c0f03ffc
noncomputable def c4075tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c33f33003cfffe3c3f8f3fe03ffb0033
noncomputable def c4075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c4075tl c4075tr
noncomputable def c4075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4075t⟩
theorem c4075tl_closed : every (GhostNGram.checkLocal c4075M c4075S 2) c4075tl.values = true := by
  decide +kernel
theorem c4075tr_closed : every (GhostNGram.checkLocal c4075M c4075S 2) c4075tr.values = true := by
  decide +kernel
theorem c4075t_closed : every (GhostNGram.checkLocal c4075M c4075S 2) c4075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c4075tl c4075tr (by decide +kernel) c4075tl_closed c4075tr_closed
noncomputable def c4075 : VerifiedNonhalting4 := ⟨c4075M,
  GhostNGram.check_neverHalts c4075M c4075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4075t_closed)⟩
noncomputable def c4076M : Machine 4 := unpackMachine4 7683044677
noncomputable def c4076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf3fc8cf2f3cbff2f0c8f3c03c4c3c00c03300cf3f32
noncomputable def c4076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4076t⟩
theorem c4076t_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076t.values = true := by
  decide +kernel
noncomputable def c4076 : VerifiedNonhalting4 := ⟨c4076M,
  GhostNGram.check_neverHalts c4076M c4076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4076t_closed)⟩
noncomputable def c4077M : Machine 4 := unpackMachine4 8963060677
noncomputable def c4077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c8ccf03c403030f030d
noncomputable def c4077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4077t⟩
theorem c4077t_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077t.values = true := by
  decide +kernel
noncomputable def c4077 : VerifiedNonhalting4 := ⟨c4077M,
  GhostNGram.check_neverHalts c4077M c4077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4077t_closed)⟩
noncomputable def c4078M : Machine 4 := unpackMachine4 9347068677
noncomputable def c4078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf0fc80f2f3cbff2f0c80f10c34c3c00c03303cf3f32
noncomputable def c4078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4078t⟩
theorem c4078t_closed : every (GhostNGram.checkLocal c4078M c4078S 1) c4078t.values = true := by
  decide +kernel
noncomputable def c4078 : VerifiedNonhalting4 := ⟨c4078M,
  GhostNGram.check_neverHalts c4078M c4078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4078t_closed)⟩
noncomputable def c4079M : Machine 4 := unpackMachine4 9475068677
noncomputable def c4079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3c3333fff2f3c83f2030ff32f0c833203c403030f0f3c0c340f2
noncomputable def c4079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4079t⟩
theorem c4079t_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079t.values = true := by
  decide +kernel
noncomputable def c4079 : VerifiedNonhalting4 := ⟨c4079M,
  GhostNGram.check_neverHalts c4079M c4079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4079t_closed)⟩
noncomputable def c4080M : Machine 4 := unpackMachine4 9539068677
noncomputable def c4080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3c3333c0030fcbff20c0c0f2f0cbf3203c403030f0f3c0c37cf2
noncomputable def c4080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4080t⟩
theorem c4080t_closed : every (GhostNGram.checkLocal c4080M c4080S 1) c4080t.values = true := by
  decide +kernel
noncomputable def c4080 : VerifiedNonhalting4 := ⟨c4080M,
  GhostNGram.check_neverHalts c4080M c4080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4080t_closed)⟩
noncomputable def c4081M : Machine 4 := unpackMachine4 9859068677
noncomputable def c4081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f20fcc30d00c0c3c03c7c32
noncomputable def c4081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4081t⟩
theorem c4081t_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081t.values = true := by
  decide +kernel
noncomputable def c4081 : VerifiedNonhalting4 := ⟨c4081M,
  GhostNGram.check_neverHalts c4081M c4081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4081t_closed)⟩
noncomputable def c4082M : Machine 4 := unpackMachine4 10115068677
noncomputable def c4082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03c83f20fcc30d00c0c3c03c7c32
noncomputable def c4082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4082t⟩
theorem c4082t_closed : every (GhostNGram.checkLocal c4082M c4082S 1) c4082t.values = true := by
  decide +kernel
noncomputable def c4082 : VerifiedNonhalting4 := ⟨c4082M,
  GhostNGram.check_neverHalts c4082M c4082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4082t_closed)⟩
noncomputable def c4083M : Machine 4 := unpackMachine4 10179068677
noncomputable def c4083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03c83f20fcc30d00c0c3c03c7c32
noncomputable def c4083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4083t⟩
theorem c4083t_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083t.values = true := by
  decide +kernel
noncomputable def c4083 : VerifiedNonhalting4 := ⟨c4083M,
  GhostNGram.check_neverHalts c4083M c4083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4083t_closed)⟩
noncomputable def c4084M : Machine 4 := unpackMachine4 9027076677
noncomputable def c4084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333fc320f34c32030c33103c403c00c0cf030f030d
noncomputable def c4084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4084t⟩
theorem c4084t_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084t.values = true := by
  decide +kernel
noncomputable def c4084 : VerifiedNonhalting4 := ⟨c4084M,
  GhostNGram.check_neverHalts c4084M c4084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4084t_closed)⟩
noncomputable def c4085M : Machine 4 := unpackMachine4 9091076677
noncomputable def c4085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333c0030337c32030c0f10034c3c00c0c3000c430d
noncomputable def c4085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4085t⟩
theorem c4085t_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085t.values = true := by
  decide +kernel
noncomputable def c4085 : VerifiedNonhalting4 := ⟨c4085M,
  GhostNGram.check_neverHalts c4085M c4085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4085t_closed)⟩
noncomputable def c4086M : Machine 4 := unpackMachine4 9347076677
noncomputable def c4086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf030fcf2ffc83c3f0c80f10c34c3c00c03303cf3f32
noncomputable def c4086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4086t⟩
theorem c4086t_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086t.values = true := by
  decide +kernel
noncomputable def c4086 : VerifiedNonhalting4 := ⟨c4086M,
  GhostNGram.check_neverHalts c4086M c4086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4086t_closed)⟩
noncomputable def c4087M : Machine 4 := unpackMachine4 9475076677
noncomputable def c4087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf030fcf2ffc83c30cc830df0c8f3c00c0c3c03c7f32
noncomputable def c4087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4087t⟩
theorem c4087t_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087t.values = true := by
  decide +kernel
noncomputable def c4087 : VerifiedNonhalting4 := ⟨c4087M,
  GhostNGram.check_neverHalts c4087M c4087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4087t_closed)⟩
noncomputable def c4088M : Machine 4 := unpackMachine4 9667076677
noncomputable def c4088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccff0c80f303c403030f030d
noncomputable def c4088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4088t⟩
theorem c4088t_closed : every (GhostNGram.checkLocal c4088M c4088S 1) c4088t.values = true := by
  decide +kernel
noncomputable def c4088 : VerifiedNonhalting4 := ⟨c4088M,
  GhostNGram.check_neverHalts c4088M c4088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4088t_closed)⟩
noncomputable def c4089M : Machine 4 := unpackMachine4 9731076677
noncomputable def c4089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cf00ff0cb30d333703330340f1c3c4c3c00c3c3030c430d
noncomputable def c4089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4089t⟩
theorem c4089t_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089t.values = true := by
  decide +kernel
noncomputable def c4089 : VerifiedNonhalting4 := ⟨c4089M,
  GhostNGram.check_neverHalts c4089M c4089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4089t_closed)⟩
noncomputable def c4090M : Machine 4 := unpackMachine4 10115076677
noncomputable def c4090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc80f30fcc30d00c0c3c03c7c32
noncomputable def c4090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4090t⟩
theorem c4090t_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090t.values = true := by
  decide +kernel
noncomputable def c4090 : VerifiedNonhalting4 := ⟨c4090M,
  GhostNGram.check_neverHalts c4090M c4090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4090t_closed)⟩
noncomputable def c4091M : Machine 4 := unpackMachine4 8963092677
noncomputable def c4091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff32f3cbff203c430d00c0c3c3cf3c32
noncomputable def c4091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4091t⟩
theorem c4091t_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091t.values = true := by
  decide +kernel
noncomputable def c4091 : VerifiedNonhalting4 := ⟨c4091M,
  GhostNGram.check_neverHalts c4091M c4091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4091t_closed)⟩
noncomputable def c4092M : Machine 4 := unpackMachine4 9027108677
noncomputable def c4092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230c830d0cc40f10f34c3c0cf0ff000c0cf000f0f3c
noncomputable def c4092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf030c0cf333fcf23fcbf320cc8f3233cbff2
noncomputable def c4092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4092tl c4092tr
noncomputable def c4092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4092t⟩
theorem c4092tl_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092tl.values = true := by
  decide +kernel
theorem c4092tr_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092tr.values = true := by
  decide +kernel
theorem c4092t_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4092tl c4092tr (by decide +kernel) c4092tl_closed c4092tr_closed
noncomputable def c4092 : VerifiedNonhalting4 := ⟨c4092M,
  GhostNGram.check_neverHalts c4092M c4092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4092t_closed)⟩
noncomputable def c4093M : Machine 4 := unpackMachine4 9091108677
noncomputable def c4093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80c300c800d0c34f3c00c0c3c03c7c32
noncomputable def c4093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4093t⟩
theorem c4093t_closed : every (GhostNGram.checkLocal c4093M c4093S 1) c4093t.values = true := by
  decide +kernel
noncomputable def c4093 : VerifiedNonhalting4 := ⟨c4093M,
  GhostNGram.check_neverHalts c4093M c4093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4093t_closed)⟩
noncomputable def c4094M : Machine 4 := unpackMachine4 9219108677
noncomputable def c4094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f10c340cd30f0f3c00c0c303cc0031
noncomputable def c4094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf003c30f333fff20ccbf32f3c80c3
noncomputable def c4094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4094tl c4094tr
noncomputable def c4094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4094t⟩
theorem c4094tl_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094tl.values = true := by
  decide +kernel
theorem c4094tr_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094tr.values = true := by
  decide +kernel
theorem c4094t_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4094tl c4094tr (by decide +kernel) c4094tl_closed c4094tr_closed
noncomputable def c4094 : VerifiedNonhalting4 := ⟨c4094M,
  GhostNGram.check_neverHalts c4094M c4094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4094t_closed)⟩
noncomputable def c4095M : Machine 4 := unpackMachine4 9347108677
noncomputable def c4095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80c300c80f10c34c3c00c03303cf3c32
noncomputable def c4095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4095t⟩
theorem c4095t_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095t.values = true := by
  decide +kernel
noncomputable def c4095 : VerifiedNonhalting4 := ⟨c4095M,
  GhostNGram.check_neverHalts c4095M c4095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4095t_closed)⟩
noncomputable def c4096M : Machine 4 := unpackMachine4 9411108677
noncomputable def c4096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0cc40f10c34c3c00c0cf03fc0f3c
noncomputable def c4096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0c3333fcf2f0c8332fccbff2
noncomputable def c4096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4096tl c4096tr
noncomputable def c4096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4096t⟩
theorem c4096tl_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096tl.values = true := by
  decide +kernel
theorem c4096tr_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096tr.values = true := by
  decide +kernel
theorem c4096t_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4096tl c4096tr (by decide +kernel) c4096tl_closed c4096tr_closed
noncomputable def c4096 : VerifiedNonhalting4 := ⟨c4096M,
  GhostNGram.check_neverHalts c4096M c4096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4096t_closed)⟩
noncomputable def c4097M : Machine 4 := unpackMachine4 9475108677
noncomputable def c4097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80c3f0c830d00c8f3c00c0c3c03c4332
noncomputable def c4097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4097t⟩
theorem c4097t_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097t.values = true := by
  decide +kernel
noncomputable def c4097 : VerifiedNonhalting4 := ⟨c4097M,
  GhostNGram.check_neverHalts c4097M c4097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4097t_closed)⟩
noncomputable def c4098M : Machine 4 := unpackMachine4 9539108677
noncomputable def c4098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf030cccf000fcf2ffc8303f0c830d00c8f3c00c0c3c03c7f32
noncomputable def c4098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4098t⟩
theorem c4098t_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098t.values = true := by
  decide +kernel
noncomputable def c4098 : VerifiedNonhalting4 := ⟨c4098M,
  GhostNGram.check_neverHalts c4098M c4098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4098t_closed)⟩
noncomputable def c4099M : Machine 4 := unpackMachine4 9667108677
noncomputable def c4099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf203cc30d00c8f3c00c0c3c03c7c32
noncomputable def c4099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4099t⟩
theorem c4099t_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099t.values = true := by
  decide +kernel
noncomputable def c4099 : VerifiedNonhalting4 := ⟨c4099M,
  GhostNGram.check_neverHalts c4099M c4099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4099t_closed)⟩
noncomputable def c4100M : Machine 4 := unpackMachine4 9859108677
noncomputable def c4100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333c0f3f3cbff2303fc320c3403203c403030f0f3c0037f32
noncomputable def c4100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4100t⟩
theorem c4100t_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100t.values = true := by
  decide +kernel
noncomputable def c4100 : VerifiedNonhalting4 := ⟨c4100M,
  GhostNGram.check_neverHalts c4100M c4100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4100t_closed)⟩
noncomputable def c4101M : Machine 4 := unpackMachine4 10115108677
noncomputable def c4101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfffcbcf20fc80f3f0c830d00c8f3c00c0c3c03c7f32
noncomputable def c4101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4101t⟩
theorem c4101t_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101t.values = true := by
  decide +kernel
noncomputable def c4101 : VerifiedNonhalting4 := ⟨c4101M,
  GhostNGram.check_neverHalts c4101M c4101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4101t_closed)⟩
noncomputable def c4102M : Machine 4 := unpackMachine4 10179108677
noncomputable def c4102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03cfcf2ffc83f3f0c830d00c8f3c00c0c3c03c7f32
noncomputable def c4102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4102t⟩
theorem c4102t_closed : every (GhostNGram.checkLocal c4102M c4102S 1) c4102t.values = true := by
  decide +kernel
noncomputable def c4102 : VerifiedNonhalting4 := ⟨c4102M,
  GhostNGram.check_neverHalts c4102M c4102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4102t_closed)⟩
noncomputable def c4103M : Machine 4 := unpackMachine4 9027116677
noncomputable def c4103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf2000c0f10c34c3c00c03303cf3c32
noncomputable def c4103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4103t⟩
theorem c4103t_closed : every (GhostNGram.checkLocal c4103M c4103S 1) c4103t.values = true := by
  decide +kernel
noncomputable def c4103 : VerifiedNonhalting4 := ⟨c4103M,
  GhostNGram.check_neverHalts c4103M c4103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4103t_closed)⟩
noncomputable def c4104M : Machine 4 := unpackMachine4 9347116677
noncomputable def c4104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcff3cbff2000c30df0c8f3c00c0c3c03c7f32
noncomputable def c4104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4104t⟩
theorem c4104t_closed : every (GhostNGram.checkLocal c4104M c4104S 1) c4104t.values = true := by
  decide +kernel
noncomputable def c4104 : VerifiedNonhalting4 := ⟨c4104M,
  GhostNGram.check_neverHalts c4104M c4104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4104t_closed)⟩
noncomputable def c4105M : Machine 4 := unpackMachine4 9475116677
noncomputable def c4105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf030cccfffcbf32f3c8003f0c830d00c8f3c00c0c3c03c4332
noncomputable def c4105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4105t⟩
theorem c4105t_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105t.values = true := by
  decide +kernel
noncomputable def c4105 : VerifiedNonhalting4 := ⟨c4105M,
  GhostNGram.check_neverHalts c4105M c4105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4105t_closed)⟩
noncomputable def c4106M : Machine 4 := unpackMachine4 9731116677
noncomputable def c4106tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f03c3c3cfc0fff00c0f03f303c3c03c30000c030300ccc0fcf0
noncomputable def c4106tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc343f0d0c3c43cf100c3433310fcc400313ccf0ff3c030c400f1
noncomputable def c4106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64572) c4106tll c4106tlr
noncomputable def c4106trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffccbf0f23cccbf3323fccbf0323f0c83fcd0333433cd3c0cbfc32
noncomputable def c4106trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c33c3ccf3f33c0c0f03c3c0c33fcfcbfff200ccc30cf
noncomputable def c4106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c4106trl c4106trr
noncomputable def c4106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c4106tl c4106tr
noncomputable def c4106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4106t⟩
theorem c4106tll_closed : every (GhostNGram.checkLocal c4106M c4106S 2) c4106tll.values = true := by
  decide +kernel
theorem c4106tlr_closed : every (GhostNGram.checkLocal c4106M c4106S 2) c4106tlr.values = true := by
  decide +kernel
theorem c4106tl_closed : every (GhostNGram.checkLocal c4106M c4106S 2) c4106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64572) c4106tll c4106tlr (by decide +kernel) c4106tll_closed c4106tlr_closed
theorem c4106trl_closed : every (GhostNGram.checkLocal c4106M c4106S 2) c4106trl.values = true := by
  decide +kernel
theorem c4106trr_closed : every (GhostNGram.checkLocal c4106M c4106S 2) c4106trr.values = true := by
  decide +kernel
theorem c4106tr_closed : every (GhostNGram.checkLocal c4106M c4106S 2) c4106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c4106trl c4106trr (by decide +kernel) c4106trl_closed c4106trr_closed
theorem c4106t_closed : every (GhostNGram.checkLocal c4106M c4106S 2) c4106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c4106tl c4106tr (by decide +kernel) c4106tl_closed c4106tr_closed
noncomputable def c4106 : VerifiedNonhalting4 := ⟨c4106M,
  GhostNGram.check_neverHalts c4106M c4106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4106t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
