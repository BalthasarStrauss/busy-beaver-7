(* BSIM7_459.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203957434999 ops=74710906 p=12 *)
Lemma bsim_459_00 : halts (TM_from_str "1RB0LG_1LC1RA_0RF1LD_1RE1RE_0LB1LE_---1RC_1RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74710922). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=370576611727199 ops=75266957 p=12 *)
Lemma bsim_459_01 : halts (TM_from_str "1RB---_1LC0LB_1LD1LB_0RE1RG_1LF1RE_0RC0RG_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75266973). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=248779752686 ops=78251155 p=12 *)
Lemma bsim_459_02 : halts (TM_from_str "1RB1LE_0RC1RF_1LD1RF_1LA0LC_1LA0LG_0RC0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 78251171). vm_cast_no_check (eq_refl (Some true)). Qed.
