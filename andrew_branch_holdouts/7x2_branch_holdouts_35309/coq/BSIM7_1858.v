(* BSIM7_1858.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1858) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=4019673289 ops=6606657 p=12 *)
Lemma bsim_1858_00 : ~ halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LG1LF_---1LB_0RE0LB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 6606673). vm_cast_no_check (eq_refl (Some false)). Qed.
