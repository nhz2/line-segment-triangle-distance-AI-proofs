# Run only with forced bounds checks. Each failing access is marked @inbounds.
Base.JLOptions().check_bounds == 1 || error("Requires julia --check-bounds=yes")
using SimplexCellLists
using StaticArrays: SVector

function expect_zero_index(action, cells, label)
    try
        action()
    catch err
        err isa BoundsError && err.a === cells && err.i == (0,) || rethrow()
        println(label, " attempted cells[0] (length ", length(cells), ")")
        return
    end
    error("Expected cells[0] in $label")
end

function reproduce(List, add!, query, arity)
    n = 2^24 + 3
    grid = List{Int,Float32}((n, 1, 1), 1f0)
    p = SVector(-8388610f0, 0f0, 0f0)
    @assert Float32(n) == n + 1
    @assert SimplexCellLists.round2grid(p * grid.inv_half_grid_spacing, grid.size) ==
        SVector(-1, 0, 0)
    # Make the query independent of the invalid insertion.
    add!(grid, ntuple(_ -> zero(p), arity)..., 1)
    expect_zero_index(grid.cells, query) do
        query((_, _, count) -> (count + 1, true), grid, p, 256f0, 0)
    end
    expect_zero_index(grid.cells, add!) do
        add!(grid, ntuple(_ -> p, arity)..., 2)
    end
end

reproduce(PointCellList, cell_point_add!, map_nearby_points, 1)
GC.gc()
reproduce(LineSegCellList, cell_line_seg_add!, map_nearby_line_segs, 2)
GC.gc()
reproduce(TriangleCellList, cell_triangle_add!, map_nearby_triangles, 3)
