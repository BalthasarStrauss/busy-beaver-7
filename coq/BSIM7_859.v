(* BSIM7_859.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102861616796552 ops=20342654 p=12 *)
Lemma bsim_859_00 : halts (TM_from_str "1RB0RC_1RC0LE_1LD0RA_0LB1RA_0LC0LF_0LC0LG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20342670). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=5217333790367 ops=20462777 p=12 *)
Lemma bsim_859_01 : halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RB1LC_1RF0RG_---1LE_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20462793). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18733155613 ops=20556118 p=8 *)
Lemma bsim_859_02 : halts (TM_from_str "1RB1RF_1RC0RC_0RD0RC_1RE1LB_0LA1RA_1LG---_0LE0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20556134). vm_cast_no_check (eq_refl (Some true)). Qed.
