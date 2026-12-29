(* BSIM7_12557.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=50088270034 ops=36913041 p=12 *)
Lemma bsim_12557_00 : ~ halts (TM_from_str "1RB1LF_1LC0RA_0RD1LB_---0LE_1RE0RF_0LG1RB_1RC1LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 36913057). vm_cast_no_check (eq_refl (Some false)). Qed.
