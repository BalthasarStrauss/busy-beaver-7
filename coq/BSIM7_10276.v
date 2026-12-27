(* BSIM7_10276.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10276) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=16080305663876 ops=43894394 p=12 *)
Lemma bsim_10276_00 : ~ halts (TM_from_str "1RB1RD_0LC---_1LF1RD_0RE1RE_1LC1RA_1LG0LF_1RG0RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 43894410). vm_cast_no_check (eq_refl (Some false)). Qed.
