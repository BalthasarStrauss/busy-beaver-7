(* BSIM7_847.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 847) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=680067521669562 ops=46195376 p=12 *)
Lemma bsim_847_00 : halts (TM_from_str "1RB0RA_1LC0LF_1RF0LD_0LE---_0LB0RF_0RA1RG_1LG1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46195392). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=44179486672247 ops=46265997 p=10 *)
Lemma bsim_847_01 : halts (TM_from_str "1RB0LB_0LC1LE_1LG0LD_1LA1LF_1LC0RF_1RE1RF_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46266013). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=44179482235330 ops=46265997 p=10 *)
Lemma bsim_847_02 : halts (TM_from_str "1RB1RC_0LC0RF_1LD1LC_1RE0LC_1RG0RA_0RE1RD_1LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46266013). vm_cast_no_check (eq_refl (Some true)). Qed.
