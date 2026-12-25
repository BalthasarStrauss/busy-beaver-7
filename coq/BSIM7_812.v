(* BSIM7_812.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 812) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42063175839 ops=30184845 p=3 *)
Lemma bsim_812_00 : halts (TM_from_str "1RB---_0LB1RC_1RD0LF_1LE0LG_0LA1LF_1LC1LD_1RB0RG") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 30184861). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=117411772840 ops=30617491 p=12 *)
Lemma bsim_812_01 : halts (TM_from_str "1RB1RG_1RC0LF_1LD0LE_1LA1LC_1RF1RD_0LD1RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30617507). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=89385063166069 ops=30689909 p=12 *)
Lemma bsim_812_02 : halts (TM_from_str "1RB---_1RC0RC_1RD1RA_0RE0LE_1LF1LA_0LG0RD_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30689925). vm_cast_no_check (eq_refl (Some true)). Qed.
