(* BSIM7_3481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62152678125320 ops=30682374 p=12 *)
Lemma bsim_3481_00 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE1RG_0LA0LB_1RA1RC_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
