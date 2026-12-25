(* BSIM7_912.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41045235233241 ops=21007548 p=12 *)
Lemma bsim_912_00 : halts (TM_from_str "1RB0RD_1LC0RB_1LG1RD_1RA1LE_1LF0LE_1LA1LC_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21007564). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10792301207614 ops=21011027 p=10 *)
Lemma bsim_912_01 : halts (TM_from_str "1RB1RA_1LC1RF_---0LD_0LE1LD_1LF1LB_1RA0RG_0RA1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21011043). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43186796003 ops=21075843 p=12 *)
Lemma bsim_912_02 : halts (TM_from_str "1RB1LA_0LC1RG_1LC1LD_1RE1RF_1RF0RC_---0LA_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075859). vm_cast_no_check (eq_refl (Some true)). Qed.
