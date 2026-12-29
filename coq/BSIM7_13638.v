(* BSIM7_13638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55599840768 ops=20231453 p=12 *)
Lemma bsim_13638_00 : halts (TM_from_str "1RB---_1RC0LG_1LD1LF_1LA0LE_1RF0LB_1LC1RB_1LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20231469). vm_cast_no_check (eq_refl (Some true)). Qed.
