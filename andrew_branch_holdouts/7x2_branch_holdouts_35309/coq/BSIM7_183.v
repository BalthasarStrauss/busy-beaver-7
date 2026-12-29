(* BSIM7_183.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 183) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12454556428 ops=485049 p=12 *)
Lemma bsim_183_00 : halts (TM_from_str "1RB0LC_0LC1RC_0RD1LD_0LE0RB_1LF0RG_1LA0RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12454556430 ops=485049 p=12 *)
Lemma bsim_183_01 : halts (TM_from_str "1RB0LC_0LC1RC_0RD1LD_0LE0RB_1LF1LG_1LA0RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12454556432 ops=485049 p=12 *)
Lemma bsim_183_02 : halts (TM_from_str "1RB0LC_0LC1RC_0RD1LD_0LE0RB_1LF1RE_1LA0RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.
