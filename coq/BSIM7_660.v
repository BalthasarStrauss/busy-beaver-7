(* BSIM7_660.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 660) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38310892757885 ops=30718258 p=12 *)
Lemma bsim_660_00 : halts (TM_from_str "1RB1LG_1LC1RF_---0LD_1LE0LD_1RB0LC_0RA0RG_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718274). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=55586325466714 ops=30943983 p=12 *)
Lemma bsim_660_01 : halts (TM_from_str "1RB1LF_1LC0LE_1RB0RD_0RG1RE_1LF1RC_0LD0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30943999). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=195468901609198 ops=31124556 p=12 *)
Lemma bsim_660_02 : halts (TM_from_str "1RB0RE_1RC---_1LD0LA_1LF1LC_1RF0LC_1RG0LD_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31124572). vm_cast_no_check (eq_refl (Some true)). Qed.
