(* BSIM7_12082.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12082) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=35994726947 ops=20782014 p=12 *)
Lemma bsim_12082_00 : ~ halts (TM_from_str "1RB0RC_0LC1RD_1RD1LB_1RE1LE_1LF1RA_---1LG_1LG1LE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 20782030). vm_cast_no_check (eq_refl (Some false)). Qed.
