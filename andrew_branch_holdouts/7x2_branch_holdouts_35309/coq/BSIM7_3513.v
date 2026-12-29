(* BSIM7_3513.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51151975320433 ops=30739552 p=12 *)
Lemma bsim_3513_00 : halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RD_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30739568). vm_cast_no_check (eq_refl (Some true)). Qed.
