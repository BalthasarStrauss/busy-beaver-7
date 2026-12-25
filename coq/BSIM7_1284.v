(* BSIM7_1284.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1284) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52283013692 ops=20869828 p=12 *)
Lemma bsim_1284_00 : halts (TM_from_str "1RB1RF_0LC1RD_1RD1LB_1RE0RF_---0RA_1LG1LB_0RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20869844). vm_cast_no_check (eq_refl (Some true)). Qed.
