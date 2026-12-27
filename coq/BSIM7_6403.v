(* BSIM7_6403.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4351315121882 ops=23464619 p=8 *)
Lemma bsim_6403_00 : halts (TM_from_str "1RB0RF_0RC1RB_1LD1RF_1LE1LD_0RB0LD_0RG1RA_---1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23464635). vm_cast_no_check (eq_refl (Some true)). Qed.
