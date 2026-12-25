(* BSIM7_046.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 46) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=309939917945 ops=47615813 p=12 *)
Lemma bsim_046_00 : halts (TM_from_str "1RB1LD_0LC0RE_1LE0RD_1LC0LG_1LF0RB_1LA0LD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47615829). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=598102690541 ops=48018738 p=12 *)
Lemma bsim_046_01 : halts (TM_from_str "1RB0LF_0LC1RB_1LA0RD_1RE0RC_0RB1LD_0LG---_0LB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018754). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83724194356 ops=48019554 p=12 *)
Lemma bsim_046_02 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RF_0LA1LE_1RF1LD_0RG0LA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
