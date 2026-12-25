(* BSIM7_072.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 72) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82068404231 ops=68548369 p=12 *)
Lemma bsim_072_00 : halts (TM_from_str "1RB1LA_1LA1RC_0RD0RB_1LD1RE_0LF0LA_1LG1LF_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68548385). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54804888287904 ops=68744405 p=12 *)
Lemma bsim_072_01 : halts (TM_from_str "1RB0LF_1RC1LD_1RD0LF_0RE0LE_1RF0RB_1LC1RG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68744421). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=183761249676633 ops=69175946 p=12 *)
Lemma bsim_072_02 : halts (TM_from_str "1RB---_1LC0RE_0LE0RD_1LG1RE_1LF1RA_0RC0LF_1RG1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 69175962). vm_cast_no_check (eq_refl (Some true)). Qed.
