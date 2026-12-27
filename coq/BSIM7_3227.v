(* BSIM7_3227.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3227) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=174966843538289 ops=26598750 p=12 *)
Lemma bsim_3227_00 : halts (TM_from_str "1RB0RA_1RC1RG_1LD0RD_1RA0LE_0LC1RF_0LD---_0RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26598766). vm_cast_no_check (eq_refl (Some true)). Qed.
