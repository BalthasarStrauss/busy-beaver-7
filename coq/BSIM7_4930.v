(* BSIM7_4930.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4930) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31583440241191 ops=28384622 p=12 *)
Lemma bsim_4930_00 : halts (TM_from_str "1RB1RF_1RC0LG_1RD1RF_1LE---_0LF1LE_1RA0RB_1LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28384638). vm_cast_no_check (eq_refl (Some true)). Qed.
