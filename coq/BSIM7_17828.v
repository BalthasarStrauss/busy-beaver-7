(* BSIM7_17828.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17828) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=40373875471 ops=24276362 p=12 *)
Lemma bsim_17828_00 : ~ halts (TM_from_str "1RB0RB_1RC0RD_1LD1LF_1LC0LE_1RA1LE_---0LG_1RE0RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 24276378). vm_cast_no_check (eq_refl (Some false)). Qed.
