(* BSIM7_186.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12454250861 ops=485049 p=12 *)
Lemma bsim_186_00 : halts (TM_from_str "1RB0LG_1LC0RE_0RF0LD_0RE1LE_0LC1RC_1RA0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12454250862 ops=485049 p=12 *)
Lemma bsim_186_01 : halts (TM_from_str "1RB0LG_1LC0RE_0RF0LD_0RE1LE_0LC1RC_1RA0RA_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12454250865 ops=485049 p=12 *)
Lemma bsim_186_02 : halts (TM_from_str "1RB0LG_1LC0RE_0RF0LD_0RE1LE_0LC1RC_1RA1LF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.
