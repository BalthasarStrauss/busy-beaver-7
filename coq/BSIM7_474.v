(* BSIM7_474.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 474) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=201201902876027 ops=53714240 p=12 *)
Lemma bsim_474_00 : halts (TM_from_str "1RB---_0RC1RA_1LD1RG_1RE0LF_1RC0RD_1LD0LF_0LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53714256). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=397555700875536 ops=71271555 p=10 *)
Lemma bsim_474_01 : halts (TM_from_str "1RB0RF_1LC0LE_0LE0LD_1LC0LD_0RA1RF_1RG---_0RB1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 71271571). vm_cast_no_check (eq_refl (Some true)). Qed.
