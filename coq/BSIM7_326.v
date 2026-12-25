(* BSIM7_326.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13351612034150 ops=60078619 p=10 *)
Lemma bsim_326_00 : halts (TM_from_str "1RB0LD_0LC1RF_1LF1LD_1RA1LE_1LC0LG_1LA0RF_---0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 60078635). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=457660128469804 ops=65096520 p=12 *)
Lemma bsim_326_01 : halts (TM_from_str "1RB1RF_1RC1LD_1LB0RF_0LC1LE_0LD---_1RC1RG_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65096536). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=424931565440164 ops=91341586 p=12 *)
Lemma bsim_326_02 : halts (TM_from_str "1RB1RA_0RC1RF_1LD0RG_0LE0LD_1RA1LD_0RA0LF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 91341602). vm_cast_no_check (eq_refl (Some true)). Qed.
