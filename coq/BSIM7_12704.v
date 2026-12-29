(* BSIM7_12704.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12704) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=201402959089 ops=30866155 p=12 *)
Lemma bsim_12704_00 : ~ halts (TM_from_str "1RB0LF_0RC0RD_1LD0RA_1RE1LD_0RG0LA_1LE1LF_---1RC") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 30866171). vm_cast_no_check (eq_refl (Some false)). Qed.
