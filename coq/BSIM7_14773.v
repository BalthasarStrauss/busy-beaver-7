(* BSIM7_14773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=60376527280 ops=22980432 p=12 *)
Lemma bsim_14773_00 : ~ halts (TM_from_str "1RB0LE_1RC1RA_1RD0RG_1RE---_1LF1LA_1RC1LF_1RG1RB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 22980448). vm_cast_no_check (eq_refl (Some false)). Qed.
