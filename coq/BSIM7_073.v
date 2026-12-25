(* BSIM7_073.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 73) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=503130765825 ops=69352682 p=12 *)
Lemma bsim_073_00 : halts (TM_from_str "1RB0RD_0RC0RG_1RD0RC_0RE0LF_1LE1RA_1LD0LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 69352698). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=230838454081 ops=69397014 p=12 *)
Lemma bsim_073_01 : halts (TM_from_str "1RB0RC_0RC1RA_1LD1LE_0LA---_0LF0LG_1RG1LA_1RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 69397030). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=2787263162366712 ops=69861597 p=8 *)
Lemma bsim_073_02 : halts (TM_from_str "1RB1LD_1RC0RD_1LA0RF_0LF1RE_1RG0RA_1LC1LE_---1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 69861613). vm_cast_no_check (eq_refl (Some true)). Qed.
