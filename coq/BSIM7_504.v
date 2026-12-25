(* BSIM7_504.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 504) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52247756548 ops=22293003 p=12 *)
Lemma bsim_504_00 : halts (TM_from_str "1RB1LB_1RC1RE_1LD1RF_1RE1LD_0LG1LF_0RG0LA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22293019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39209587386 ops=22293003 p=12 *)
Lemma bsim_504_01 : halts (TM_from_str "1RB1LB_1RC1RE_1LD1RF_1RE1LD_1RB1LF_0RG0LA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22293019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39209579812 ops=22293003 p=12 *)
Lemma bsim_504_02 : halts (TM_from_str "1RB1LE_1RC1RA_1LD1RE_0LA1LD_0RG0LF_1RB1LB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22293019). vm_cast_no_check (eq_refl (Some true)). Qed.
