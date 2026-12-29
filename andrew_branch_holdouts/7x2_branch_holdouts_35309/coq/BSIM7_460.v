(* BSIM7_460.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 460) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41268651200 ops=840752 p=12 *)
Lemma bsim_460_00 : halts (TM_from_str "1RB1RE_1LC---_1RA1LD_1LC0LD_0RF0RD_1RG0RD_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 840768). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=8609610802 ops=848122 p=12 *)
Lemma bsim_460_01 : ~ halts (TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0RG---_0RB1LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 848138). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=35562858944 ops=850675 p=12 *)
Lemma bsim_460_02 : halts (TM_from_str "1RB---_0LC0LB_1RD1LD_1RE1RF_1LC0RC_0RG1LB_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 850691). vm_cast_no_check (eq_refl (Some true)). Qed.
