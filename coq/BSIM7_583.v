(* BSIM7_583.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 583) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=220363997661 ops=52084354 p=12 *)
Lemma bsim_583_00 : halts (TM_from_str "1RB1RA_1LC1LF_0LD0LB_1RE1RG_0RA1RF_1LB0RE_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52084370). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=466496573561 ops=52255477 p=12 *)
Lemma bsim_583_01 : halts (TM_from_str "1RB0RD_0LC1LC_1LD0LB_1RE0RF_---1RF_1RG0RB_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52255493). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=177820086698 ops=52273137 p=12 *)
Lemma bsim_583_02 : halts (TM_from_str "1RB1RG_1LC1RA_1LE1LD_0LB0LC_0RF1LD_---1RE_1LD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52273153). vm_cast_no_check (eq_refl (Some true)). Qed.
