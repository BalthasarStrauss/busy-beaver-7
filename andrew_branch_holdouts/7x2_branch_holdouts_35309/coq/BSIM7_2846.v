(* BSIM7_2846.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2846) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35113209575 ops=25633862 p=12 *)
Lemma bsim_2846_00 : halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_0LG0LF_1RA1LE_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
