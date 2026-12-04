import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c1931M : Machine 4 := unpackMachine4 1064749567
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ffbc32f0f8ffef3f7c3133f7cfc0000cfc00c4c32
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 1064781567
noncomputable def c1932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c330ff8ffe30c8ffdfff4cfef3f7c3d33f40310000cfc0fc43fd
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1932t⟩
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  decide +kernel
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 1064789567
noncomputable def c1933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c83fe00c400033f0cfd
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1933t⟩
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  decide +kernel
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 1067845567
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0cc3fe33fbcfe3ff8c32f0cbcfc0000cfc00c7c3e
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 12591045567
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f0ccff23cc8cf20ff80310cc4cfc00000c03ff0c32
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fc0f0c3c00ff3cfff3303cf0f
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 25391045567
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c033f0331
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 2357445567
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33130c7c31fff33fc3ff0031f3f30fc33f03c00003000c0f03fc
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fffef0ccccf0ff8ff2ffcbcf2f0c8cf20fc8ffe
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 8757445567
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c80310cc4c323cf0cfc00003c030f0ffc
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf303f83fef0cfff3
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 11317445567
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23fc8f320cc4c3233c8cfc3ff03c000000c003f0031
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33ff33f3cc3fe0cf8f3ef0cfff3
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 12597445567
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc83fe30c8f3233c8ffc00c43c000000c033f0331
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 15157445567
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3103cc7f3fc0fff3fffc0c3f3f0fc000000fc0fc0f033fc
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcfffe3c0ccf0ff00ff8f3fe0cfc83ff23c3f80ffe
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 17717445567
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf200c433130c83fc3ff0cfc00003c0f3f3ffc
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe3fcbc3e0ffbc33
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 18997445567
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3233cbffc00c4331f3f03fc00003c033f0ffc
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc333fc83fe3ffbc3f
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 21557445567
noncomputable def c1944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ccff20ffbc3f30c80310cc4cfc00003c03ff0cf2
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1944t⟩
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  decide +kernel
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 24117445567
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc4c3233c83fc00003c033f0031
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc3333f83fe3ffbc3f
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 25397445567
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c033f0331
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 1080661567
noncomputable def c1947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbc3330c8cfe0ff800d03340310000cfc0fc43cd
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1947t⟩
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  decide +kernel
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 1080669567
noncomputable def c1948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0cc0fe33f83fe0fc43cd0000cfc00c4c32
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1948t⟩
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  decide +kernel
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 1080693567
noncomputable def c1949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccffe33f83fef0ccc320fc43cd3ff00000c00cfc00c4f32
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1949t⟩
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  decide +kernel
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 1080733567
noncomputable def c1950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0ccc3233f83fe00c43f10000cfc3ff03fd
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1950t⟩
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  decide +kernel
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 1080741567
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f40310000cfcf3f3c31
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefffbc323ff7ffd30c8cfe
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 1080749567
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccfe0ff8ffe0fc43fd0000cfc00c4c32
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 1080781567
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccfe0ff8ffe0fc43fd0000cfc00c4c32
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 12603845567
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe00cc3f23cc8cf23fc80310cc4cfc00000c03ff0c32
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33cc0ff03fff3fccfcf3003c30f
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 15163845567
noncomputable def c1955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff8cfe0ffbc3330cbffc00c4cfc0003c3cf3f03f2
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1955t⟩
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  decide +kernel
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 25403845567
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8cf20fc803100003c033f0331
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 2367045567
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c833130c8c31cff0031f0c7cfcc3f0cfcc0f0000c0003c003f03fc
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c3f3f03fccffff83fe3ff8ff2f3c83f2ffcbc33
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 4927045567
noncomputable def c1958tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00fbc0fe0c0c833f20ffc83ffc000c430fc000000fc00cff00f31
noncomputable def c1958tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c0ff33ffccf0cf3c0ccf0f3f0ff80ffef3ff8f3f3
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1958t⟩
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tl.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tr.values = true := by
  decide +kernel
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 8767045567
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c80310cc4c323cf0cfc00003c030f0ffc
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0ffccfcf303f83fef0cc3f3
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 11327045567
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3e0cf83f23cc8cf23fc8c3200c43310ff00000f00cfc3ff0332
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf033fc0ffc3cccf3fcfcf30fcc0f3f0cff3333cfff3
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 12607045567
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc83fe30c8f3233c8ffc00c43c000000c033f0331
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fff3003fcf3f0cff330fccc0f
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 15167045567
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc80f310c0cbfffc0fff0fffc000c4f3fcfc3f033fc0c3f0000003f03f03c3c3f3f3fc
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff03ffc3fff0cffc0ff33c3fcf3ff3fff80ffe0fff833fe3c3f803fe3cff8f033
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 17727045567
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f8cfef0c8cf23fc80310cc4cfc00003c0f3f0c32
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f30ff8ffefffbc3f
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 19007045567
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff8c3233c8ff2f3f003100003c033f0331
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ffffbc330fcccff
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 21567045567
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcfff0ccff20ff83f330c80310cc4cfc00003c03ff0cf2
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 24127045567
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cf20fc8ff200c433100003c033f0c32
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 25407045567
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c033f0331
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 2306245587
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3100c4c313ff03fccff3ffc33f00fcc3f03c00003000c0f3cfc
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff03cff3ffcfccff3cfc3333cccf230cbc323fc83f3
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 3586253587
noncomputable def c1969tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3fc000f00fc0f033c000000c0c300fc0
noncomputable def c1969tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc37f31c03430d0cc73310ff0031c0c4f31
noncomputable def c1969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1969tll c1969tlr
noncomputable def c1969trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc8cf2f3c8ff20f373cdfc340cdc334c32
noncomputable def c1969trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfcfc0f03cf0f30fcfccf
noncomputable def c1969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1969trl c1969trr
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1969t⟩
theorem c1969tll_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tll.values = true := by
  decide +kernel
theorem c1969tlr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tlr.values = true := by
  decide +kernel
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1969tll c1969tlr (by decide +kernel) c1969tll_closed c1969tlr_closed
theorem c1969trl_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969trl.values = true := by
  decide +kernel
theorem c1969trr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969trr.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1969trl c1969trr (by decide +kernel) c1969trl_closed c1969trr_closed
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 3586261587
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc32f0cc00d0000cfc00c40cd
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 3586277587
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc33003c0cd0000cfc00c4c32
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 3586293587
noncomputable def c1972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3cffcccf32f0cfcf30f340310334cfc00003003ff0c32
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1972t⟩
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  decide +kernel
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 3586301587
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3373313cc7f3100c70310000cfcf3f0331
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc3330c8cf2f3cbc0f
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 3586309587
noncomputable def c1974tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc40f3103ff03ffc3fff003fc0cff030fc000000fc03c3f0f3fc
noncomputable def c1974tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c8033233f37cfcd0c0c8c3cdf0f37c0cd00334c0cd00f340fcd
noncomputable def c1974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c1974tll c1974tlr
noncomputable def c1974trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cc33f3fc0cc30f33c3cc33f20ffc83f323ccc80f323fcc8f033
noncomputable def c1974trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3cffcf0cf3cf3cf03f3ffff33c33c3ff3fcfcc0ff33ffcc03cf
noncomputable def c1974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1974trl c1974trr
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1974t⟩
theorem c1974tll_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tll.values = true := by
  decide +kernel
theorem c1974tlr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tlr.values = true := by
  decide +kernel
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c1974tll c1974tlr (by decide +kernel) c1974tll_closed c1974tlr_closed
theorem c1974trl_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974trl.values = true := by
  decide +kernel
theorem c1974trr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974trr.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1974trl c1974trr (by decide +kernel) c1974trl_closed c1974trr_closed
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 3586333587
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c0fd30cbc3333f00310000c0030f003d
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 3586341587
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fc3330cbc320f3c0fdf0c4c3d00c400033f3cfcc0c70fd
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 3586357587
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3fc33303c3cfc0c40fd0000cfc00c4c32
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 3586373587
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf4333df3cf7c03d000c40f31f0cf430fc03f00ffc000f0000003c300fcc03cf000cfc
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf00f3cf3cf3c33cf03300fccfccf0cfcbcffd0c0cbccfdf03f40cfdf0ff43ff2
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 3586389587
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c80fdc3f4c3200c70310000cfcf3f303d
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cff0cfc0fcfc8ff2ffc8ccf
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 3586397587
noncomputable def c1980tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff7cffd00ff400fdf03f7c3fd03cc43ffc000c430fc000000fc00cff3c03d
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3c03cf3ffccf0cf3cf3c03f33cfccf0330cfc83ff23c3cc0ff3
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1980t⟩
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980tl.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 4869445587
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc7cf313fcc40f31c00c7c031c3cc730fc000f030fcc0f000000c000003c0f0f000031
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3cf00f3f03cf3c33c00f3c03cff0cfc033bc00e0033b33f2cc0c833f2fcfc8f033
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 4875845587
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30cb0000382000a00016297b5c6b2de100011acb6e41b5c6b2de1732c0000e080072635930daf098d64c30cb000989c00000000401ccb000989c000a00262b00000002281
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39804c6b6d7860131adb000004c5c5c1b58131c575ed604c715f6bda6355ca658e000120f6bc00096465e180002c980070009646003698d57280558000483
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61740157734) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4c6a04c40048000), (unpackWindows 12 3 5 0xdaf6006f6bc6196732c003978601cc5ed60dac0028000), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61740157734) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 4879045587
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28ca0000382000a0001629775c732bd100011ccaee4175c732bd173280000e080072639930bae898e64c28ca000989c00000000401cca000989c000a00262b00000002281
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d604c699d7758131a675d18000289c0e60131cd35d1804c734c0558000483000004c5c5eebba6395cabae8002591800ba6395ca650e000120c0e60000a27
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879086662) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4c7204c40048000), (unpackWindows 12 3 5 0xbaee005e8ca3994bae8003974601cc5dd60bac0028000), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879086662) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 4885445587
noncomputable def c1984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3cffccc3cef0cfcf33cc803130c8cfc00003003ff00ce
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1984t⟩
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  decide +kernel
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 4888645587
noncomputable def c1985tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc4f331fc0c400313c0c403313fff3f0fc0fff030fc00003c0fc3c3f3fffc
noncomputable def c1985tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc83ff20cfc8f0f2fc3c8f3f2fc0cbc0320c0c8ff3103cc43f31ffcc430f2
noncomputable def c1985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c1985tll c1985tlr
noncomputable def c1985trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033f3f380fce33f3b303330f3bc0ce00f3800cefffcbc00e3033bc3ce
noncomputable def c1985trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c0fcf3cf3ff3cf0ff3ff0cf00f3ff00ffcfccf00f3c33c33cf
noncomputable def c1985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1985trl c1985trr
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1985t⟩
theorem c1985tll_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tll.values = true := by
  decide +kernel
theorem c1985tlr_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tlr.values = true := by
  decide +kernel
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c1985tll c1985tlr (by decide +kernel) c1985tll_closed c1985tlr_closed
theorem c1985trl_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985trl.values = true := by
  decide +kernel
theorem c1985trr_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985trr.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1985trl c1985trr (by decide +kernel) c1985trl_closed c1985trr_closed
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 4891845587
noncomputable def c1986tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc40f3103ff03ffc3fff003fc0cff030fc000000fc03c3f0f3fc
noncomputable def c1986tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x338c0ce0cfc83ff2f00380f320fcc833323c0c803323ccc8ff32
noncomputable def c1986tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1986tll c1986tlr
noncomputable def c1986trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cc33f3fc0cc30f33c3cccfcef3f3bc3ce00f38c3ce03f38f033
noncomputable def c1986trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3cffcf0cf3cf3cf03f3ffff33c33c3ff3fcfcc0ff33ffcc03cf
noncomputable def c1986tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1986trl c1986trr
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1986t⟩
theorem c1986tll_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986tll.values = true := by
  decide +kernel
theorem c1986tlr_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986tlr.values = true := by
  decide +kernel
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1986tll c1986tlr (by decide +kernel) c1986tll_closed c1986tlr_closed
theorem c1986trl_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986trl.values = true := by
  decide +kernel
theorem c1986trr_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986trr.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1986trl c1986trr (by decide +kernel) c1986trl_closed c1986trr_closed
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 4895045587
noncomputable def c1987tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaba5d978cc000b78de2b0aba25978cca4e8965e33293a000989c0000000040000025971000001765c40000280098ac
noncomputable def c1987tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000162800032e2281a4e80000e0a93a5e378cc2ae898de33293a26378cc2ae978de3300000002281
noncomputable def c1987tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2833165940940) c1987tlll c1987tllr
noncomputable def c1987tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x293a26379b22ae9765e6ca93a5d979b22ae898de6c8aba25979b2000b765d628aba00099b2a4e800266ca93a25979b2
noncomputable def c1987tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d78dd9180072637646a4e898dd91a93a2597646a4e978de6c80070009646a4e8002591a93a5d97646
noncomputable def c1987tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737222556082) c1987tlrl c1987tlrr
noncomputable def c1987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 710505866) c1987tll c1987tlr
noncomputable def c1987trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1749812cbd39d26000289c000012cbbb00011bb2eec00046f17179d0e000120c0558000483000004c5c5d7498000a27
noncomputable def c1987trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d26cbc6f4e7498131bd30156cbc6f4e749c6ecbd35d26cbb2f4e749b2ecbd35d271bb2f4d7498131bd3
noncomputable def c1987trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2699790830547) c1987trll c1987trlr
noncomputable def c1987trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2749b2eca5f9d2604b297c055b2eca5f5d26cbb297c055812ca5f01571bc6f4d749c6f1bd39d271bc6f4d749812ca5f
noncomputable def c1987trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9d271bc697e749b2f1a5f5d271bc697e7498131a5f5d271bb297e749c6eca5f5d2604c697d749b2f1a5f
noncomputable def c1987trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23025601119) c1987trrl c1987trrr
noncomputable def c1987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2699843017683) c1987trl c1987trr
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2833166595654) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbc6e98deecba5978de2cbc4098c6ec65d804b00048000), (unpackWindows 7 3 5 0x149d0aba4e935d2602ac0028000), c1987t⟩
theorem c1987tlll_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tlll.values = true := by
  decide +kernel
theorem c1987tllr_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tllr.values = true := by
  decide +kernel
theorem c1987tll_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2833165940940) c1987tlll c1987tllr (by decide +kernel) c1987tlll_closed c1987tllr_closed
theorem c1987tlrl_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tlrl.values = true := by
  decide +kernel
theorem c1987tlrr_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tlrr.values = true := by
  decide +kernel
theorem c1987tlr_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737222556082) c1987tlrl c1987tlrr (by decide +kernel) c1987tlrl_closed c1987tlrr_closed
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 710505866) c1987tll c1987tlr (by decide +kernel) c1987tll_closed c1987tlr_closed
theorem c1987trll_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987trll.values = true := by
  decide +kernel
theorem c1987trlr_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987trlr.values = true := by
  decide +kernel
theorem c1987trl_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2699790830547) c1987trll c1987trlr (by decide +kernel) c1987trll_closed c1987trlr_closed
theorem c1987trrl_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987trrl.values = true := by
  decide +kernel
theorem c1987trrr_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987trrr.values = true := by
  decide +kernel
theorem c1987trr_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23025601119) c1987trrl c1987trrr (by decide +kernel) c1987trrl_closed c1987trrr_closed
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2699843017683) c1987trl c1987trr (by decide +kernel) c1987trl_closed c1987trr_closed
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2833166595654) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 4907845587
noncomputable def c1988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff0cc0fec3f83cff0cb03130cbcfc0000cfc00c4c3e
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1988t⟩
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  decide +kernel
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 4911045587
noncomputable def c1989tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x736979de6d28da5e779b4001d79de6d1cda26379b4a36898de6d0aba5e779b4001c98de6d000280098ac000b79de2b1cda000989c000000004000005e77100a3680026270aba26379b4
noncomputable def c1989tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x736979ddb3a8da5e776cea36898ddb38aba26376ce736898ddb38aba5e776cea3680025b18002de7758a001c0025b1a8da000038200013b88a05cda0000382000a00016280075e776c6
noncomputable def c1989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1989tll c1989tlr
noncomputable def c1989trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5d1b1bcef4db46c6f3bd301571bcef4d7468131bd36d1a04c6f4c0e6c6f3bd300013bceeedb468000a2700011bceeec0004ef17170156000120c0000131717039a000289c0e68131bd3
noncomputable def c1989trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1746cef3a5f6d1b3bce97c055cef3a5f5d1b1bce97db46c6f3a5f039b3bce97db468131a5f01571bce97db46cef3bd3039b3bcef4d746cef3bd35d1a04c697c0e6c6f3a5f
noncomputable def c1989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23034018771) c1989trl c1989trr
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1873545266307) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179dd31bcef38de604c40048000), (unpackWindows 10 3 5 0x28da39b42ae80039b46ae8d039a02ac0028000), c1989t⟩
theorem c1989tll_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tll.values = true := by
  decide +kernel
theorem c1989tlr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tlr.values = true := by
  decide +kernel
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1989tll c1989tlr (by decide +kernel) c1989tll_closed c1989tlr_closed
theorem c1989trl_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989trl.values = true := by
  decide +kernel
theorem c1989trr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989trr.values = true := by
  decide +kernel
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23034018771) c1989trl c1989trr (by decide +kernel) c1989trl_closed c1989trr_closed
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1873545266307) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 4923845587
noncomputable def c1990tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cbf0f2f00c830320c3c8fffcffff030fc00003c0fc0fff00031
noncomputable def c1990tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe303fbfff2300fbc03e03fc83ff20cfc8f3f2fcfc8fff2
noncomputable def c1990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1990tll c1990tlr
noncomputable def c1990trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f33c03f30333c0ccf3f303ff8cffe00ff8c3fef0ffbcffe
noncomputable def c1990trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff3cf03f3c3fcf00f3c33cf0c33cf0cffc33cf3cf
noncomputable def c1990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c1990trl c1990trr
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1990t⟩
theorem c1990tll_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tll.values = true := by
  decide +kernel
theorem c1990tlr_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tlr.values = true := by
  decide +kernel
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1990tll c1990tlr (by decide +kernel) c1990tll_closed c1990tlr_closed
theorem c1990trl_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990trl.values = true := by
  decide +kernel
theorem c1990trr_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990trr.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c1990trl c1990trr (by decide +kernel) c1990trl_closed c1990trr_closed
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 4927045587
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03f803fef00f833f20ffc800fe03cc43ffc000c430fc000000fc00cff03032
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3c03cf3ffccf0cf3cf3c03f33cfccf03303ffbcffe3c3cc0ff3
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 8706245587
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc3cff0cff33f3cc03130c8cfc00003003ff0f32
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 11269445587
noncomputable def c1993tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf00cfcf3f30c0000300003003c0
noncomputable def c1993tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0c8f3130c7c310cc7f31
noncomputable def c1993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1993tll c1993tlr
noncomputable def c1993trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3830e3c38c0ef3c8ff2ffcbc0e
noncomputable def c1993trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fc0f33cc3f33fcfccf
noncomputable def c1993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1993trl c1993trr
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1993t⟩
theorem c1993tll_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tll.values = true := by
  decide +kernel
theorem c1993tlr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tlr.values = true := by
  decide +kernel
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1993tll c1993tlr (by decide +kernel) c1993tll_closed c1993tlr_closed
theorem c1993trl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993trl.values = true := by
  decide +kernel
theorem c1993trr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993trr.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1993trl c1993trr (by decide +kernel) c1993trl_closed c1993trr_closed
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
