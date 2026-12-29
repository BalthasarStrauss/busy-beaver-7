(* BSIM7_3982.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3982) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75607307649 ops=37335595 p=6 *)
Lemma bsim_3982_00 : halts (TM_from_str "1RB0RF_1LC0LG_0RD0LC_0LB1RE_0RA0RB_1RA1RC_---1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 37335611). vm_cast_no_check (eq_refl (Some true)). Qed.
