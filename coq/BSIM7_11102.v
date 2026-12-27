(* BSIM7_11102.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18030112046 ops=32170716 p=4 *)
Lemma bsim_11102_00 : halts (TM_from_str "1RB---_0LB0RC_1RD0LE_1RE0RA_0RF1LF_0LG1LB_1LC0LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 32170732). vm_cast_no_check (eq_refl (Some true)). Qed.
