(* BSIM7_3284.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3284) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52025058923 ops=28749649 p=6 *)
Lemma bsim_3284_00 : halts (TM_from_str "1RB0RE_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB0RG_1RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 28749665). vm_cast_no_check (eq_refl (Some true)). Qed.
