(* BSIM7_367.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 367) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59373961375002 ops=32880720 p=12 *)
Lemma bsim_367_00 : halts (TM_from_str "1RB1LD_1LC1LF_---1LD_0RE0LG_1RA1LF_1RF0RD_1LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32880736). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=939782900737 ops=48018738 p=12 *)
Lemma bsim_367_01 : halts (TM_from_str "1RB0RB_1LC0LG_1LD0RC_1RE0LF_1LA0RB_0LE---_1RB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018754). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31995290131642 ops=48800094 p=12 *)
Lemma bsim_367_02 : halts (TM_from_str "1RB0LG_1LC1LB_1RE0LD_0LE1RF_0RF0RC_1LA1RD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48800110). vm_cast_no_check (eq_refl (Some true)). Qed.
