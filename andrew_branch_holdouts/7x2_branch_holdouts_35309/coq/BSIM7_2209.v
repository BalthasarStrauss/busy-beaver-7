(* BSIM7_2209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6540453762393 ops=10991424 p=12 *)
Lemma bsim_2209_00 : halts (TM_from_str "1RB1LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RD_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 10991440). vm_cast_no_check (eq_refl (Some true)). Qed.
