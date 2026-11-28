#=============================================================================
 Julia 1.10: the parts of the compiler interface that changed in 1.11
=============================================================================#

# The statements of an `InstructionStream`, called `inst` before Julia 1.11.
@static if hasfield(InstructionStream, :stmt)
    ir_stmts(ir::IRCode) = ir.stmts.stmt
else
    ir_stmts(ir::IRCode) = ir.stmts.inst
end

# A try's enter: an `EnterNode` from Julia 1.11 on, `Expr(:enter, catch_dest)` before.
# Julia 1.10 also pops handlers by count (`Expr(:leave, n)`), not by naming their
# enters, so only the 1.11 form can be structured (`ingest(...; exceptions=:structured)`).
@static if isdefined(Core, :EnterNode)
    is_enter(@nospecialize(s)) = s isa Core.EnterNode
    enter_catch_dest(e::Core.EnterNode) = e.catch_dest
else
    is_enter(@nospecialize(s)) = s isa Expr && s.head === :enter
    enter_catch_dest(e::Expr) = e.args[1]::Int
end

# Statement flags. Julia 1.10 has no flag for termination (1.11 has one it never
# sets) and none for the absence of undefined behavior; in 1.10 that can occur in a
# statement of an `@inbounds` region.
@static if isdefined(CC, :IR_FLAG_NOUB)
    const IR_FLAGS_REMOVABLE = CC.IR_FLAGS_REMOVABLE
    const IR_FLAG_TERMINATES = CC.IR_FLAG_TERMINATES
    const IR_FLAG_NOUB = CC.IR_FLAG_NOUB
    no_undefined_behavior(flag) = flag & IR_FLAG_NOUB != 0
else
    const IR_FLAGS_REMOVABLE = CC.IR_FLAG_EFFECT_FREE | CC.IR_FLAG_NOTHROW
    const IR_FLAG_TERMINATES = UInt32(0)
    const IR_FLAG_NOUB = UInt32(0)
    no_undefined_behavior(flag) = flag & CC.IR_FLAG_INBOUNDS == 0
end

# `IRCode` statement flags: 32 bits from Julia 1.11 on, 8 bits before. Structured
# IR keeps 32; a flag that came from Julia 1.10 IR fits back into 8.
const IRFlag = eltype(fieldtype(InstructionStream, :flag))
ir_flag_vector(flags::AbstractVector) = convert(Vector{IRFlag}, flags)

# What holds elements rather than fields: `Memory` from Julia 1.11 on, `Array` before.
@static if isdefined(Core, :GenericMemory)
    const ElementStorage = Core.GenericMemory
else
    const ElementStorage = Array
end

# The dominator tree of a CFG; Julia 1.10 builds it from the blocks.
@static if hasmethod(CC.construct_domtree, Tuple{CFG})
    using Compiler: construct_domtree
else
    construct_domtree(cfg::CFG) = CC.construct_domtree(cfg.blocks)
end

# Strongly connected components and irreducible loops of a CFG (Julia 1.11).
@static if isdefined(CC, :CFGReachability)
    using Compiler: CFGReachability, bb_unreachable, bb_in_irreducible_loop
else
    include("compat/tarjan.jl")
end
