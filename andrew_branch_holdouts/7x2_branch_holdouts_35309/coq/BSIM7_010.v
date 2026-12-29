(* BSIM7_010.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=915783731 ops=265033 p=4 *)
Lemma bsim_010_00 : ~ halts (TM_from_str "1RB1LG_1LC1RE_1LD0LB_1LA1LB_1LE0RF_0RD0LG_0RA---") c0.
Proof. apply (accel_nonhalts _ 4 (N.to_nat 200000) 265049). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=687160625 ops=265033 p=4 *)
Lemma bsim_010_01 : ~ halts (TM_from_str "1RB1LG_1LC1RE_1LD0LB_1LA1LB_1LE0RF_0RD1RB_0RA---") c0.
Proof. apply (accel_nonhalts _ 4 (N.to_nat 200000) 265049). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=12067073770 ops=273083 p=12 *)
Lemma bsim_010_02 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_0RE0LB_1RF0RA_1RA0RG_0RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 273099). vm_cast_no_check (eq_refl (Some true)). Qed.
