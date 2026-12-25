(* BSIM7_707.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 707) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1170446378106 ops=34640454 p=6 *)
Lemma bsim_707_00 : halts (TM_from_str "1RB1RF_1LC1RD_0LD0RB_1LE0RA_1RF0LC_1RA1RG_1RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 34640470). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=23586483352190 ops=34660970 p=12 *)
Lemma bsim_707_01 : halts (TM_from_str "1RB1LB_1LC0LA_1RD1LB_1RF1RE_0RA1RD_---0RG_1RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34660986). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76365040496720 ops=34737663 p=12 *)
Lemma bsim_707_02 : halts (TM_from_str "1RB0LD_0LC0RB_1RA1LC_1LG1LE_0LF1RC_0RF1LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34737679). vm_cast_no_check (eq_refl (Some true)). Qed.
