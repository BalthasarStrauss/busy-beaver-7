(* BSIM7_7060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7060) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3239037099741 ops=36672445 p=8 *)
Lemma bsim_7060_00 : halts (TM_from_str "1RB---_0RC0RD_1RD1LF_1LE0RB_1LE1LC_1RG0LG_0LA0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36672461). vm_cast_no_check (eq_refl (Some true)). Qed.
