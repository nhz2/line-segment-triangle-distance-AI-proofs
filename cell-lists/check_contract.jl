# Focused checks of the SimplexCellLists.jl 0.3.5 query contract.
#   julia --project=. --startup-file=no --check-bounds=yes check_contract.jl
using SimplexCellLists, StaticArrays, Test
include("upstream.jl")
check_upstream()

# Compute the error bound from CellLists.margin before rounding test cutoffs.
margin(L::F) where {F<:AbstractFloat} =
    64 * big(eps(F)) * big(L) + sqrt(sqrt(big(floatmin(F))))

exact_vector(v) = SVector{3,Rational{BigInt}}(v)

function calls(grid, pos, cutoff, stop=typemax(Int); query=map_nearby)
    query(grid, pos, cutoff, Tuple[]) do entry, sep, log
        push!(log, (entry, sep))
        log, length(log) < stop
    end
end

function check_cutoffs(F, origin, ex, ey)
    # Each object has distance d from the origin and largest coordinate d.
    # Include zero, subnormal coordinates and both sides of the m/64
    # threshold used internally by the proof.
    min_spacing = sqrt(sqrt(big(floatmin(F))))
    limit = sqrt(sqrt(big(floatmax(F)))) / 4
    for d in (zero(F), nextfloat(zero(F)), F(min_spacing/128),
              F(8 * min_spacing), one(F), prevfloat(F(limit)))
        E = margin(d)
        spacing = max(d/4, F(min_spacing, RoundUp))
        lo = prevfloat(F(big(d) - E, RoundUp))
        hi = nextfloat(F(big(d) + E, RoundDown))
        @test lo < big(d) - E <= nextfloat(lo)
        @test prevfloat(hi) <= big(d) + E < hi
        @test min_spacing <= spacing < limit && d < limit
        for (List, vertices) in (
            (PointCellList, SA[d * ex]),
            (LineSegCellList, SA[d * (ex - ey), d * (ex + ey)]),
            (TriangleCellList,
                SA[SVector(d, -d, -d), SVector(d, d, -d), SVector(d, zero(F), d)]))
            grid = List{Int,F}((12, 12, 12), spacing)
            cell_add!(grid, vertices, 1)
            exact_vertices = map(exact_vector, vertices)
            @test dist_sqr(SA[exact_vector(origin)], exact_vertices) == Rational{BigInt}(d)^2
            @test isempty(calls(grid, origin, lo))
            entry, sep = only(calls(grid, origin, hi))
            @test entry.id == 1
            @test abs(sqrt(BigFloat(sum(abs2, exact_vector(sep)))) - d) <= E
            @test dist_sqr(SA[exact_vector(sep)], exact_vertices) <= E^2
        end
    end
end

@testset "Cell list contract for $F" for F in (Float32, Float64)
    origin = zero(SVector{3,F})
    ex, ey = SVector{3,F}(1, 0, 0), SVector{3,F}(0, 1, 0)

    @testset "Closest cutoffs strictly outside the accuracy interval" begin
        # Keep the fourth-root term even at the largest Float64 coordinates.
        setprecision(BigFloat, 1024) do
            check_cutoffs(F, origin, ex, ey)
        end
    end

    @testset "Generic methods and compatibility wrappers" begin
        for (List, vertices, add!, query, clear!) in (
            (PointCellList, SA[ex], cell_point_add!, map_nearby_points, cell_points_clear!),
            (LineSegCellList, SA[ex, ey], cell_line_seg_add!, map_nearby_line_segs, cell_line_segs_clear!),
            (TriangleCellList, SA[origin, ex, ey], cell_triangle_add!, map_nearby_triangles, cell_triangles_clear!))
            packed, separate, legacy = ntuple(_ -> List{Int,F}((4, 4, 4), one(F)), 3)
            for id in (7, 7, 8)
                @test cell_add!(packed, vertices, id) === nothing
                @test cell_add!(separate, vertices..., id) === nothing
                @test add!(legacy, vertices..., id) === nothing
            end
            entries(g) = [c.list[1:c.len] for c in g.cells]
            @test entries(packed) == entries(separate) == entries(legacy)
            log = calls(packed, origin, F(2))
            @test [e.id for (e, _) in log] == [7, 7, 8]
            @test calls(separate, origin, F(2)) == calls(legacy, origin, F(2); query) == log
            @test calls(packed, origin, F(2), 2) == calls(legacy, origin, F(2), 2; query) == log[1:2]
            # NaN has no extended real value. Only the memory theorem covers it.
            @test_throws InexactError calls(packed, origin, F(NaN))
            @test cell_clear!(packed) === nothing
            @test clear!(legacy) === nothing
            @test isempty(calls(packed, origin, F(2)))
            @test isempty(calls(legacy, origin, F(2); query))
        end
    end

    @testset "Rounding onto a cell face" begin
        # The exact point is in the first cell. Scaling rounds x to the
        # boundary of the second. The query must still find it there.
        h = F === Float64 ? 1.5 : 1.7f0
        p = prevfloat(-h / 2) * ex
        @test Rational{BigInt}(p[1]) < -Rational{BigInt}(h) / 2
        grid = PointCellList{Int,F}((3, 1, 1), h)
        cell_add!(grid, p, 7)
        @test [c.len for c in grid.cells] == [0, 1, 0]
        entry, sep = only(calls(grid, p, one(F)))
        @test entry.id == 7 && iszero(sep)
    end

    @testset "Constructor limits for $List" for List in (PointCellList, LineSegCellList, TriangleCellList)
        small = List{Int,F}((1, 1, 1), one(F))
        @test Base.elsize(small.cells) == 16
        # The first rejected count fits in Int64, but the byte count does not.
        sz = (2^20, 2^20, 2^19)
        @test prod(sz) == 2^59
        @test all(n -> 1 <= n <= maxintfloat(F), sz)
        @test_throws ArgumentError List{Int,F}(sz, one(F))
        @test_throws OverflowError List{Int,F}((2^21, 2^21, 2^21), one(F))
    end

    @testset "Entry identity, order, and multiplicity" begin
        points = PointCellList{Int,F}((1, 1, 1), one(F))
        cell_add!(points, origin, 1)
        far = SVector{3,F}(Inf, Inf, Inf)
        cell_add!(points, far, 2)
        log = calls(points, origin, F(Inf))
        @test [(e.id, e.pos, s) for (e, s) in log] == [(1, origin, origin), (2, far, far)]
        @test calls(points, origin, F(Inf), 1) == log[1:1]

        segments = LineSegCellList{Int,F}((1, 1, 1), one(F))
        cell_add!(segments, origin, ex, 1)
        cell_add!(segments, origin, ey, 1)
        log = calls(segments, origin, one(F))
        @test [(e.id, e.p0, e.d_hat, s) for (e, s) in log] ==
            [(1, origin, ex, origin), (1, origin, ey, origin)]
        @test_throws ArgumentError cell_add!(segments, origin, far, 2)
        @test calls(segments, origin, one(F)) == log

        triangles = TriangleCellList{Int,F}((4, 4, 4), one(F))
        for _ in 1:2
            cell_add!(triangles, origin, ex, ey, 1)
        end
        log = calls(triangles, origin, one(F))
        @test [e.id for (e, _) in log] == [1, 1]
        @test log[1] == log[2]
        cell_clear!(triangles)
        @test isempty(calls(triangles, origin, one(F)))
        cell_add!(triangles, origin, ey, ex, 2)
        @test only(calls(triangles, origin, one(F)))[1].id == 2

        single = TriangleCellList{Int,F}((1, 1, 1), one(F))
        cell_add!(single, origin, ex, ey, 1)
        entry, _ = only(calls(single, origin, one(F)))
        @test entry.box_ends == 0x3f
    end

    @testset "Triangle ownership and the two separation bounds" begin
        # The owner cell is selected from the box. The nearest triangle point is (4,4,0).
        g = TriangleCellList{Int,F}((20, 20, 20), one(F))
        cell_add!(g, origin, 8ex, 8ey, 1)
        p = SVector{3,F}(8, 8, 0)
        entry, _ = only(calls(g, p, F(6)))
        index = only(i for i in eachindex(g.cells)
            if any(g.cells[i].list[j] == entry for j in 1:g.cells[i].len))
        owner = Tuple(CartesianIndices(Tuple(g.size))[index]) .- 1
        near = SimplexCellLists.round2grid(SVector{3,F}(4, 4, 0) * g.inv_half_grid_spacing, g.size)
        @test owner == (18, 18, 10)
        @test Tuple(near) == (14, 14, 10)

        # A rounded tie selects the edge. The exact nearest point lies in the face.
        g = TriangleCellList{Int,F}((4, 4, 4), one(F))
        cell_add!(g, origin, ex, ey, 1)
        δ = F === Float32 ? F(2)^(-13) : F(2)^(-27)
        p = SVector{3,F}(δ, F(1)/4, 1)
        _, sep = only(calls(g, p, F(2)))
        E = margin(one(F))
        exact_sep = SVector{3,F}(0, 0, -1)
        @test sqrt(sum(abs2, big.(sep) .- big.(exact_sep))) > E
        @test abs(sqrt(sum(abs2, big.(sep))) - 1) <= E
        @test big.(p) .+ big.(sep) == SVector(0, 1//4, 0)
    end
end
