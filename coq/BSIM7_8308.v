(* BSIM7_8308.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8308) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737622582575 ops=39059683 p=12 *)
Lemma bsim_8308_00 : halts (TM_from_str "1RB---_1RC0LF_0RD0RB_1RE0LB_1LF1RA_1LB0LG_1LF1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39059699). vm_cast_no_check (eq_refl (Some true)). Qed.
