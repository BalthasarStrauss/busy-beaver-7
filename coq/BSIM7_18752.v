(* BSIM7_18752.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18752) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20343858428539 ops=24751902 p=10 *)
Lemma bsim_18752_00 : halts (TM_from_str "1RB0RF_1RC0RG_0RD1RA_0RE0LF_1RF1RA_1LD1LC_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24751918). vm_cast_no_check (eq_refl (Some true)). Qed.
