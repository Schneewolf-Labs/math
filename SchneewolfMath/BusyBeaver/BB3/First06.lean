import SchneewolfMath.BusyBeaver.BB3Check

set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace SchneewolfMath.BusyBeaver

theorem first06_checked : checkFirst3 (false, .R, some 1) = true := by decide +kernel

end SchneewolfMath.BusyBeaver
