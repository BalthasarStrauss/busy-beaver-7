(* BSIM7_17664.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610633009 ops=24826835 p=12 *)
Lemma bsim_17664_00 : halts (TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LG---_1LC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
