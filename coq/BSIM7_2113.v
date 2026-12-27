(* BSIM7_2113.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15422231000712 ops=29984602 p=8 *)
Lemma bsim_2113_00 : halts (TM_from_str "1RB---_1RC0LD_1RD0RA_1LE1RC_0LB0LF_0LG1LE_1LD0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29984618). vm_cast_no_check (eq_refl (Some true)). Qed.
