(* BSIM7_136.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18738967506 ops=468436 p=8 *)
Lemma bsim_136_00 : halts (TM_from_str "1RB0RC_1LC0RE_0LD1LB_1RA0LG_1RF0LB_1RA0RF_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 468452). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11166124632 ops=472147 p=12 *)
Lemma bsim_136_01 : halts (TM_from_str "1RB1LA_1RC1RG_0LD1LC_1RG1LE_1RC0LF_1LA---_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 472163). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10819938233 ops=472274 p=8 *)
Lemma bsim_136_02 : halts (TM_from_str "1RB0RA_0LC0RC_---1RD_0LE1RA_1LF1LE_1RC1LG_0LC0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 472290). vm_cast_no_check (eq_refl (Some true)). Qed.
