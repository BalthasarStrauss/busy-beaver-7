(* BSIM7_15496.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15496) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52261172283791 ops=26277923 p=12 *)
Lemma bsim_15496_00 : halts (TM_from_str "1RB1LE_1RC0RC_1LD0RB_1LA0LC_0LF0LC_1LG1RB_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26277939). vm_cast_no_check (eq_refl (Some true)). Qed.
