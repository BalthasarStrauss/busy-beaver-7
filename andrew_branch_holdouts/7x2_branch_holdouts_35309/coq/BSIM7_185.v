(* BSIM7_185.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 185) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12454098073 ops=485049 p=12 *)
Lemma bsim_185_00 : halts (TM_from_str "1RB0LF_1LC0RG_0RE0LD_0RE1LG_1RA1LE_---1LA_0LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12454098069 ops=485049 p=12 *)
Lemma bsim_185_01 : halts (TM_from_str "1RB0LF_1LC0RG_0RE0LD_0RE1LG_1RA1LF_---1LA_0LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12454098071 ops=485049 p=12 *)
Lemma bsim_185_02 : halts (TM_from_str "1RB0LF_1LC0RG_0RE0LD_0RE1LG_1RA1RF_---1LA_0LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.
