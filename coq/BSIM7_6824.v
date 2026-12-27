(* BSIM7_6824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67085629762 ops=24809967 p=12 *)
Lemma bsim_6824_00 : halts (TM_from_str "1RB0LE_1LB1RC_0RD1LC_---1RA_1RA1RF_1RE1LG_0RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24809983). vm_cast_no_check (eq_refl (Some true)). Qed.
