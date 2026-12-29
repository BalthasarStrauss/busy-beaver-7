(* BSIM7_1320.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18273972011048025 ops=480745200 p=12 *)
Lemma bsim_1320_00 : halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE0LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 480745216). vm_cast_no_check (eq_refl (Some true)). Qed.
