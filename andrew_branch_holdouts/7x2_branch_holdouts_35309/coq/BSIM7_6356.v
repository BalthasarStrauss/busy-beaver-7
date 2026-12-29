(* BSIM7_6356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26125896080 ops=115857571 p=2 *)
Lemma bsim_6356_00 : halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RA0RF_1RG---_1RF1LB") c0.
Proof. apply (accel_halts _ 2 (N.to_nat 200000) 115857587). vm_cast_no_check (eq_refl (Some true)). Qed.
