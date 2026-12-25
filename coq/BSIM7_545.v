(* BSIM7_545.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 545) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87513298594 ops=31336656 p=12 *)
Lemma bsim_545_00 : halts (TM_from_str "1RB1RD_1LC0RE_0RA1LB_1LG1LE_1RG0LF_1LE1RC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31336672). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70299912521 ops=31374918 p=12 *)
Lemma bsim_545_01 : halts (TM_from_str "1RB1RD_0RC0RE_1LD1RA_0LC1LF_1LE1LA_---1RG_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31374934). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83233038348 ops=31417829 p=12 *)
Lemma bsim_545_02 : halts (TM_from_str "1RB1RC_1LC0LA_0RA0LD_1LE0LA_1RF1RG_0LB1RE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31417845). vm_cast_no_check (eq_refl (Some true)). Qed.
