(* BSIM7_184.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 184) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12454556428 ops=485049 p=12 *)
Lemma bsim_184_00 : halts (TM_from_str "1RB0LC_0LC1RC_0RD1LD_0LE0RB_1LF1RG_1LA0RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12454098069 ops=485049 p=12 *)
Lemma bsim_184_01 : halts (TM_from_str "1RB0LF_1LC0RG_0RE0LD_0RE1LG_1RA0LF_---1LA_0LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12454098070 ops=485049 p=12 *)
Lemma bsim_184_02 : halts (TM_from_str "1RB0LF_1LC0RG_0RE0LD_0RE1LG_1RA0RA_---1LA_0LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.
