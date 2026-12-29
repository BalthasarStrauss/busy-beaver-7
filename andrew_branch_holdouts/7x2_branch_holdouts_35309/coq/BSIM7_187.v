(* BSIM7_187.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12454250861 ops=485049 p=12 *)
Lemma bsim_187_00 : halts (TM_from_str "1RB0LG_1LC0RE_0RF0LD_0RE1LE_0LC1RC_1RA1LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12454250863 ops=485049 p=12 *)
Lemma bsim_187_01 : halts (TM_from_str "1RB0LG_1LC0RE_0RF0LD_0RE1LE_0LC1RC_1RA1RG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18678575106 ops=485054 p=12 *)
Lemma bsim_187_02 : halts (TM_from_str "1RB0LD_1RC0RB_1LA1LF_0LG1LE_1LC---_1LG1LA_0RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485070). vm_cast_no_check (eq_refl (Some true)). Qed.
