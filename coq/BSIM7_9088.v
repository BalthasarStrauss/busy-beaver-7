(* BSIM7_9088.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9088) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16321741079202 ops=22808828 p=10 *)
Lemma bsim_9088_00 : halts (TM_from_str "1RB1RF_0LC1RF_0LF1LD_0LE---_1RC0LF_1LG0RA_1LD1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22808844). vm_cast_no_check (eq_refl (Some true)). Qed.
