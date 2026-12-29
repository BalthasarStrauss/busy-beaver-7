(* BSIM7_381.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38135828673 ops=699082 p=9 *)
Lemma bsim_381_00 : halts (TM_from_str "1RB1LF_0LC1LG_0RE1LD_1LE1RF_1RF0LA_1LB0RF_---0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 699098). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28728507157 ops=702935 p=12 *)
Lemma bsim_381_01 : halts (TM_from_str "1RB0RC_1LA1RB_0RF1RD_1LE1RA_0LC0LE_0RB0RG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 702951). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28728507163 ops=702935 p=12 *)
Lemma bsim_381_02 : halts (TM_from_str "1RB0RC_1LA1RB_0RF1RD_1LE1RA_0LC0LE_0RB1RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 702951). vm_cast_no_check (eq_refl (Some true)). Qed.
