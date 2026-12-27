(* BSIM7_2078.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2078) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73075448773761 ops=29715323 p=12 *)
Lemma bsim_2078_00 : halts (TM_from_str "1RB1RF_1RC1LB_1RD0RF_1RE0RA_1RF0LE_1LG1RD_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29715339). vm_cast_no_check (eq_refl (Some true)). Qed.
