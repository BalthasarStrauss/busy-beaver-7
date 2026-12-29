(* BSIM7_3464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74583166116570 ops=30682374 p=12 *)
Lemma bsim_3464_00 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_0RE0RG_0LB1RA_1LD1RC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
