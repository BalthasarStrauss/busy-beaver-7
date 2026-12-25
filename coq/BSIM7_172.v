(* BSIM7_172.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 172) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175922028228432 ops=41384117 p=8 *)
Lemma bsim_172_00 : halts (TM_from_str "1RB1RA_1LC0RG_1RD0LD_0LE1LC_1RF1LD_1LA---_1LD1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41384133). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108358106412 ops=51796309 p=12 *)
Lemma bsim_172_01 : halts (TM_from_str "1RB1RF_0RC1LE_1LD1RB_0LE1RB_0RF0LC_1RA0RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51796325). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=919485344102599 ops=56578052 p=12 *)
Lemma bsim_172_02 : halts (TM_from_str "1RB1LC_0LC0RG_1LF0LD_1RE---_1LA0RB_1LA0LF_1RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56578068). vm_cast_no_check (eq_refl (Some true)). Qed.
