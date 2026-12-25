(* BSIM7_772.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 772) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146020630380910 ops=40447887 p=12 *)
Lemma bsim_772_00 : halts (TM_from_str "1RB1LE_0RC1RF_1LD0RA_1LE0LD_1RC1LD_---0RG_1RC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40447903). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=3476199169103 ops=40489508 p=4 *)
Lemma bsim_772_01 : halts (TM_from_str "1RB0LE_1RC0RB_0RD0RA_1LE0RF_1LA0LC_0LF1LG_1LD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 40489524). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29189686926145 ops=40496489 p=8 *)
Lemma bsim_772_02 : halts (TM_from_str "1RB0LC_1LC1RF_1RE1LD_0LC1LD_0RA0RA_1RG0RB_---1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.
