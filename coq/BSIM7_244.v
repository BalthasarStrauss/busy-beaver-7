(* BSIM7_244.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32499421551663 ops=24416733 p=12 *)
Lemma bsim_244_00 : halts (TM_from_str "1RB0RC_0LC1RF_1RA0LD_1LC0RE_1LB0RD_0RB0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24416749). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39397391493149 ops=28955046 p=12 *)
Lemma bsim_244_01 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_0RG0LA_0RB0RE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28955062). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36764523024257 ops=31316831 p=12 *)
Lemma bsim_244_02 : halts (TM_from_str "1RB1LF_1RC1RG_1RD0RA_0RE0LE_1LE1RC_0LA0LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31316847). vm_cast_no_check (eq_refl (Some true)). Qed.
