# Both Julia checks must exercise the implementation transcribed in Model.lean.
using SimplexCellLists, SHA

const UPSTREAM = "SimplexCellLists.jl 0.3.5 (commit 3a49ac76c4daa890236f99fcee105702a395a66b)"

function check_upstream()
    Sys.WORD_SIZE == 64 || error("The cell list model assumes 64-bit Julia")
    pkgversion(SimplexCellLists) == v"0.3.5" || error("Expected $UPSTREAM")
    sources = (
        "SimplexCellLists.jl" => "2f1a4eb9eb0a88cb36a6e01eb992898452b1c4b28b74584ef5f1a73ec4dea5ba",
        "pointcelllist.jl" => "aa7928e03707cf54e3ef619251f231d187e2d4c91e7753705a71f27959e9e9cc",
        "linesegcelllist.jl" => "db745f98a35e807255ee1ff348f0fa45724a15765caa1d906b33267ad103217a",
        "trianglecelllist.jl" => "eca55e6821f277acedc815be4a1dc81c326f83697535bf1fad8d282d55f25608",
        "distances.jl" => "cdd29e8492a81ba0946bf0a121aa4fc258df933d242e9f61826c0aabc9823bb8",
        "util.jl" => "ddcdc2d36f85328454a8246389de082ce558766f5d8b79078208aa2005db65df",
    )
    for (name, hash) in sources
        path = pkgdir(SimplexCellLists, "src", name)
        bytes2hex(open(sha256, path)) == hash || error("$path differs from $UPSTREAM")
    end
    println("Checked sources against ", UPSTREAM)
end
