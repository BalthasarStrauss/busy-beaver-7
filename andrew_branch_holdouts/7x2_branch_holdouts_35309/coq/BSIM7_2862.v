(* BSIM7_2862.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2862) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35101527497 ops=25633862 p=12 *)
Lemma bsim_2862_00 : halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_1RE1LD_1RG1RB_1RA1LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
