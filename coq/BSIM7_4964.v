(* BSIM7_4964.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4964) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74726435785 ops=32425220 p=12 *)
Lemma bsim_4964_00 : halts (TM_from_str "1RB0RF_0LC0RG_---1LD_0LE1LB_1RE1LA_1LC1RF_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32425236). vm_cast_no_check (eq_refl (Some true)). Qed.
