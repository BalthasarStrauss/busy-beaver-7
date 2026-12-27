(* BSIM7_4946.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45746328211881 ops=30617273 p=10 *)
Lemma bsim_4946_00 : halts (TM_from_str "1RB0LB_1RC1LB_1RD1LA_1RE0RF_1LA0RA_0RG1RD_---0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30617289). vm_cast_no_check (eq_refl (Some true)). Qed.
