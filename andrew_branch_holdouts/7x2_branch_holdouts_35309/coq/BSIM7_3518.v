(* BSIM7_3518.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3518) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51151968791547 ops=30765532 p=12 *)
Lemma bsim_3518_00 : halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LE1RC_1RF0LA_0LB1LF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30765548). vm_cast_no_check (eq_refl (Some true)). Qed.
