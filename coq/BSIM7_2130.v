(* BSIM7_2130.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2130) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37852366460455 ops=30192070 p=12 *)
Lemma bsim_2130_00 : halts (TM_from_str "1RB1LD_1LC0RB_1RE1RA_1LG0LE_1LF0LC_1LB0LA_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30192086). vm_cast_no_check (eq_refl (Some true)). Qed.
