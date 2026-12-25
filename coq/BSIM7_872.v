(* BSIM7_872.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610632985 ops=25172760 p=12 *)
Lemma bsim_872_00 : halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB0LG_0RG---_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301545669593 ops=25172760 p=12 *)
Lemma bsim_872_01 : halts (TM_from_str "1RB1LG_1LC0RF_0LD0RD_1LA0LE_1LB0LA_1RB0RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=70702813328 ops=25288798 p=10 *)
Lemma bsim_872_02 : ~ halts (TM_from_str "1RB0LD_1LC1RF_0LG1LD_1LE0LC_0RF0RA_1LA1RE_---1LF") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 25288814). vm_cast_no_check (eq_refl (Some false)). Qed.
