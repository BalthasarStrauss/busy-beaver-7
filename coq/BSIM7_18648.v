(* BSIM7_18648.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18648) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8296409084314 ops=24176175 p=12 *)
Lemma bsim_18648_00 : halts (TM_from_str "1RB1RF_1RC1RF_0LD0LF_1RE1LE_0LC1LD_1RG0RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24176191). vm_cast_no_check (eq_refl (Some true)). Qed.
