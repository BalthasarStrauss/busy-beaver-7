(* BSIM7_139.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173353482871292 ops=23356986 p=11 *)
Lemma bsim_139_00 : halts (TM_from_str "1RB0LE_1RC0RG_1LD1RE_0LA0RE_0RF1RE_1LD1RB_---0LC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 23357002). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92296082837 ops=26595142 p=12 *)
Lemma bsim_139_01 : halts (TM_from_str "1RB1RA_1LC0RC_---0LD_0LE1LF_1RE0RA_1LC0RG_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26595158). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=81952165622 ops=31284443 p=8 *)
Lemma bsim_139_02 : halts (TM_from_str "1RB0RF_1LC0RG_1LA0LD_0LE0LF_1RF---_0LB1RB_1LF0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31284459). vm_cast_no_check (eq_refl (Some true)). Qed.
