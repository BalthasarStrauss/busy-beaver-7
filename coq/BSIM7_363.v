(* BSIM7_363.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26932687763380 ops=21266923 p=12 *)
Lemma bsim_363_00 : halts (TM_from_str "1RB---_0RC0RF_1LD0RD_0RE0LA_0LF1LE_1RA0LG_0LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21266939). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36875977249423 ops=25364354 p=7 *)
Lemma bsim_363_01 : halts (TM_from_str "1RB1LD_1RC1RB_1LD0RE_1RE0LD_1RF1RG_0LA0RA_0RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25364370). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=117619402790 ops=28055248 p=12 *)
Lemma bsim_363_02 : halts (TM_from_str "1RB0RA_1RC0RE_1RD0RF_1RE---_1LF0LE_1RA1RG_0RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28055264). vm_cast_no_check (eq_refl (Some true)). Qed.
