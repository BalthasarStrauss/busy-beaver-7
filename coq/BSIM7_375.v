(* BSIM7_375.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 375) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123492480629441 ops=34342108 p=7 *)
Lemma bsim_375_00 : halts (TM_from_str "1RB1LD_1LC0RF_0RA0RA_1LE---_0LC1RG_0RE1RA_0LF0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=345045934718749 ops=38914388 p=12 *)
Lemma bsim_375_01 : ~ halts (TM_from_str "1RB1LC_1RC1RF_0LD0RD_1LA1LE_0RG0LA_0RB0RE_---0LB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 38914404). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=121495965007 ops=48102729 p=12 *)
Lemma bsim_375_02 : halts (TM_from_str "1RB1LE_1LC0LA_1RB1LD_0LB0LA_1RF1LG_0RA0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48102745). vm_cast_no_check (eq_refl (Some true)). Qed.
