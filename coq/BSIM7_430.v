(* BSIM7_430.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53098203221699 ops=35296937 p=12 *)
Lemma bsim_430_00 : halts (TM_from_str "1RB0LE_0RC1LG_0RD---_0RE1RD_0RF1LA_1LD1RB_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35296953). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=176357471014538 ops=40760274 p=12 *)
Lemma bsim_430_01 : halts (TM_from_str "1RB1LA_1RC0LB_0RD1LF_1RE1RD_0RF1RG_1LB1RA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40760290). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=326217556517575 ops=41357020 p=12 *)
Lemma bsim_430_02 : halts (TM_from_str "1RB0RF_1RC1RD_0LD0RA_1LA0RE_1LF---_0LG1RB_1LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41357036). vm_cast_no_check (eq_refl (Some true)). Qed.
