(* BSIM7_544.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 544) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87485118122 ops=31304706 p=12 *)
Lemma bsim_544_00 : halts (TM_from_str "1RB0RF_1RC1RA_0RD1LG_0LE---_1LA1LB_1RG1LD_1LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304722). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=109356392028 ops=31304707 p=12 *)
Lemma bsim_544_01 : halts (TM_from_str "1RB0RG_1RC1RA_1LD1LF_---0LE_1LA1LB_1LC0RG_1RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304723). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=87544825996 ops=31336656 p=12 *)
Lemma bsim_544_02 : halts (TM_from_str "1RB1LC_1LC0RD_1RC1LB_1LF1RE_0RA1LF_1RG0LD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31336672). vm_cast_no_check (eq_refl (Some true)). Qed.
