# Remaining work for a fresh session

Repo: `/mnt/nvme02/work/tinydng` · Lean project: `lean/` · HEAD is green
(`lake build` 97 jobs, `bash tests/check_no_sorry.sh` ok).

The full formalization is committed: Phases 1–4, opcode-list document
invariants, predictor value specs, scatter addressing through
`scatterBlockWith_get`, decode value specs through `decodeImage_get` (with
`hdisj` derivable via `img_hdisj`), the strip/tile segment-disjointness chain,
PackBits refinement (`packbitsDecode_spec`), and LZW output/chunk specs
(`lzwDecode_chunks`, `lzwDecode_chunks_code`, `lzwDecode_mem_chunk`).

## Done: LzwInv-threaded LZW chunk theorem

Status: complete. `lzwDecode_go_chunks_codes` / `lzwDecode_chunks_codes` in
`lean/Dng/Proofs/Lzw.lean` thread `LzwInv nextCode prev pfx` and
`sfx.size = 4096` through the loop; the KwKwK chunk is tagged `nextCode`
in the dictionary-update branch (`chunkOk_kwkwk`) and `prev` when the
dictionary is full (4096 cannot expand). The `lzwFirstChar = none`
sub-branch is impossible under the invariant. `lake build` (97 jobs),
`check_no_sorry.sh`, `dngunit` and `dngdiff` all pass.

Historical goal: thread `LzwInv nextCode prev pfx` (and `sfx.size = 4096`) through
`lzwDecode_go_chunks_code` so the **KwKwK chunk is tagged with `nextCode`**
inside the loop (the committed version tags it with `prev`, which is still an
actual code it expands; `chunkOk_kwkwk` proves the `nextCode` tag under
`LzwInv` as a standalone fact).

Why it was hard: the branch-scope plumbing in the ~10-branch loop induction.
Each `split at h` creates an inaccessible hypothesis; the invariant must be
updated per branch and the `ih` call arity/order re-aligned.

### Approach that should work

1. **Start from a blank page, not from the committed proof.** Copy the branch
   structure of `lzwDecode_go_chunks_code` but put the invariant in the
   statement from the start:
   ```lean
   theorem lzwDecode_go_chunks_inv (input : ByteArray) (outCap : Nat) :
       ∀ (fuel bitpos nextCode codeSize prev : Nat)
         (out : Array UInt8) (pfx : Array Nat) (sfx : Array UInt8) (out' : Array UInt8),
         LzwInv nextCode prev pfx → sfx.size = 4096 →
         lzwDecode.go input outCap fuel bitpos nextCode codeSize prev out pfx sfx = some out' →
         ∃ chunks, out'.toList = out.toList ++ (chunks.map Prod.fst).flatten ∧
           ∀ p ∈ chunks, ChunkOkCode p.2 p.1
   ```
2. In each branch, after the relevant `split at h`, establish the facts in
   scope *immediately*:
   - `prev < nextCode` via `prev_lt_of_lzwInv hinv hprev`
     (`hprev : ¬ (prev == 4096) = true` from the branch),
   - `code ≤ nextCode` via `code_le_of_not_bad hbad`,
   - `nextCode < 4096` from the split hypothesis (omega can see it).
3. Invariant transitions per recursive call:
   - reset (`code == 256`): `lzwInv_reset hinv`, `sfx.size` unchanged;
   - `prev == 4096` branch: `LzwInv nextCode code pfx` directly
     (code < 256 ≤ 258 ≤ nextCode);
   - dictionary update (`nextCode < 4096`): `lzwInv_set hinv hprev hnext hcode`
     with `by rw [Array.size_set!]; exact hszf` for `sfx`;
   - no update (`nextCode ≥ 4096`): `LzwInv nextCode code pfx` with
     `nextCode = 4096` (omega from `hle` of the invariant and the branch).
4. KwKwK tag: `((s.push fc).toList, nextCode)` with
   `chunkOk_kwkwk hinv hnext hprev hszf hexp hfc`.
5. Compile with `lake env lean` on the scratch, then integrate and gate
   (`lake build` exit code checked directly, then
   `bash tests/check_no_sorry.sh`).

### Pitfalls learned the hard way

- A scratch declaration that collides with a committed name is **rejected
  without checking its proof**; rename before trusting a green scratch.
- `ByteArray.get!` is `x.data[i]!`; `ByteArray.toList` is a loop with no
  core bridge lemmas (state list specs over `input.data.toList`).
- `split at h` branch order is not always source order; trace it.
- Multi-line `by` blocks inside tactic arguments break on indentation; use
  single-line `by ... ; ...` forms or proper bullets.
- Never commit through a chained command that can mask `lake build`'s exit
  code; check `$?` directly.

## Available supporting lemmas (all committed)

`LzwInv`, `lzwInv_init`, `lzwInv_reset`, `lzwInv_set`, `lzwInv_prev`,
`dict_set_ok`, `code_le_of_not_bad`, `prev_lt_of_lzwInv`, `chunkOk_kwkwk`,
`lzwChain_stable`, `lzwChain_set_eq`, `lzwExpand_kwkwk`, `lzwExpand_some`,
`lzwExpand_content`, `lzwChain_length_le`, `lzwExpand_byte`,
`foldl_push_array_toList`.

## Optional further work (not started)

- PackBits: byte-provenance corollary at the packet level (public wrapper
  done: `packbitsDecode_mem`).
- LZW: tie the chunk code sequence to the codes read from the bit stream
  (needs a code-sequence spec mirroring the decoder's cursor). **Done:**
  `lzwCodes` mirrors the cursor and
  `lzwDecode_go_chunks_codes` proves the chunk-tag sequence is a prefix of
  it, with `codeSize ≤ 12` threaded and every KwKwK chunk tagged
  `nextCode`.
- Any new decode/metadata specs suggested by `FORMALIZATION_LOG.md`.
