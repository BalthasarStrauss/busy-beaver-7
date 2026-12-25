(* BSIM7_010.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102370791521 ops=23620561 p=12 *)
Lemma bsim_010_00 : halts (TM_from_str "1RB1LB_0LC1RF_1LA1LD_1RE0RA_1LA0LB_1RD0RG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23620577). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46800910145594 ops=23663527 p=12 *)
Lemma bsim_010_01 : halts (TM_from_str "1RB1LC_0LA0RD_1RA0LC_1RE0RG_0RF0LF_1LC1LA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23663543). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=80361619866738 ops=23730289 p=12 *)
Lemma bsim_010_02 : halts (TM_from_str "1RB0RF_1LC0LB_1RE1RD_0RA1RE_1LB1RD_1RA1RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23730305). vm_cast_no_check (eq_refl (Some true)). Qed.
