import CellLists

/-! SimplexCellLists.jl 0.3.5, commit `3a49ac76c4daa890236f99fcee105702a395a66b`. -/

open CellLists

#check @points_contract
#check @segments_contract
#check @triangles_contract
#check @ObjRules.map_nearby
#print margin
#print axioms margin_eq
#print axioms u_big_le
#print axioms visit_budget
#print axioms cutoff_budget
#print axioms project_long
#print axioms line_opt
#print axioms triangle_underflow
#print axioms triangle_sqrt_upper
#print axioms points_contract
#print axioms segments_contract
#print axioms triangles_contract
#print axioms mem_objCalls
#print axioms ObjRules.within
#print axioms ObjRules.map_nearby
#print axioms ObjRules.point_entry
#print axioms ObjRules.segment_entry
#print axioms ObjRules.triangle_entry
#print axioms runCalls_prefix
#print axioms Contract.query_eq
#print axioms pointEmits_unique
#print axioms segEmits_unique
#print axioms triEmits_unique
#print axioms new_result
#print axioms new_ok
#print axioms new_ok_iff
#print axioms new_counts
#print axioms new_error
#print axioms queryBounds_inBox
#print axioms round2grid_int64
#print axioms faces_int64
#print axioms linear_int64
#print axioms growth_int64
#print axioms points_add
#print axioms segments_add
#print axioms triangles_add
#print axioms points_memory
#print axioms segments_memory
#print axioms triangles_memory
#print axioms Counterexample.rejected
#print axioms Counterexample.points
#print axioms Counterexample.segments
#print axioms Counterexample.triangles
