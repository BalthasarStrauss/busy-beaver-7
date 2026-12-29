(* BSIM7_14178.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=40373875481 ops=24276362 p=12 *)
Lemma bsim_14178_00 : ~ halts (TM_from_str "1RB0RF_1RC1LB_1RD0RD_1RE0RF_1LF1LG_1LE0LB_---0LA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 24276378). vm_cast_no_check (eq_refl (Some false)). Qed.
