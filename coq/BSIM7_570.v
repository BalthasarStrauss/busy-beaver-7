(* BSIM7_570.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746908276 ops=48019554 p=12 *)
Lemma bsim_570_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RF_0RB1LE_1RB1LD_0RG0LA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125506826348 ops=48019554 p=12 *)
Lemma bsim_570_01 : halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_0LG1LE_0RG0LF_1RA1LE_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83746946126 ops=48030790 p=12 *)
Lemma bsim_570_02 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RF_1RF1LE_1LG1LD_0RB0LA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48030806). vm_cast_no_check (eq_refl (Some true)). Qed.
