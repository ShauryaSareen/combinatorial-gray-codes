import Four
namespace Four
set_option maxRecDepth 60000
set_option maxHeartbeats 90000000
theorem first2 : go 23 2 1 0 3 8 7 8 (1 <<< 228) = false := by decide +kernel
#print axioms first2
end Four
