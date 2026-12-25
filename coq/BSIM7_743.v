(* BSIM7_743.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 743) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7461661920097 ops=30838943 p=4 *)
Lemma bsim_743_00 : halts (TM_from_str "1RB0RB_1RC1RA_0RD0RF_1LE1RE_1LC---_1RA0LG_1LF0LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 30838959). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46352085132085 ops=30938361 p=12 *)
Lemma bsim_743_01 : halts (TM_from_str "1RB0RE_0RC1RF_1LD0LD_1LE1RG_1RB0LD_0RA0RD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30938377). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=121750683698413 ops=30947452 p=12 *)
Lemma bsim_743_02 : halts (TM_from_str "1RB0LE_0LC0RC_1RE0RD_0LE---_1LF0RG_1RB0LF_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30947468). vm_cast_no_check (eq_refl (Some true)). Qed.
