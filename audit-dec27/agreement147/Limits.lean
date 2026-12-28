import Numbers
namespace Numbers147
/- The arithmetic used for two separate upper bounds on success. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem eightShared :
    100 * total 998 464 (advance 998 464) 71 < 49 * 2^999 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sixAny :
    100 * 35 * advance 998 499 < 49 * 2^999 := by decide +kernel
#print axioms eightShared
#print axioms sixAny
end Numbers147
