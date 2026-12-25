(* BSIM7_818.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53707743363072 ops=33999133 p=12 *)
Lemma bsim_818_00 : halts (TM_from_str "1RB0RF_0RC1LE_0LD---_1LE1LG_1RA0LD_0RE1RD_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33999149). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=79672578464933 ops=34113024 p=7 *)
Lemma bsim_818_01 : halts (TM_from_str "1RB0RC_0LA1RG_1RD1LB_1LC0RE_0RB1RF_1RD---_1RD0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34113040). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=24550757342921 ops=34303344 p=12 *)
Lemma bsim_818_02 : halts (TM_from_str "1RB1LA_1RC0LC_1LD1LB_1LF1LE_---0LA_1RG0RF_0LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34303360). vm_cast_no_check (eq_refl (Some true)). Qed.
