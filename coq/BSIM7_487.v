(* BSIM7_487.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20018188304975 ops=20717306 p=12 *)
Lemma bsim_487_00 : halts (TM_from_str "1RB0LG_1LC1RE_1LD0LB_1RB1RF_0RB1RE_---0LA_1LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20717322). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20018248331966 ops=20717335 p=12 *)
Lemma bsim_487_01 : halts (TM_from_str "1RB0RC_1LC1LE_1RA1LD_0LC1LD_---0RF_1LC0RG_1RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20717351). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=552902745878 ops=23506086 p=12 *)
Lemma bsim_487_02 : halts (TM_from_str "1RB1LC_1LA0RE_0LD0LD_1LB0LF_0RB1RB_0LB1LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23506102). vm_cast_no_check (eq_refl (Some true)). Qed.
