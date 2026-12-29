(* BSIM7_034.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 34) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=905810266 ops=213870 p=12 *)
Lemma bsim_034_00 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE0RG_1LF1LE_1RA0LE_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 213886). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=903789480 ops=213891 p=12 *)
Lemma bsim_034_01 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE0RG_1LF1LE_1RA0LE_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 213907). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=903789482 ops=213891 p=12 *)
Lemma bsim_034_02 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE0RG_1LF1LE_1RA0LE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 213907). vm_cast_no_check (eq_refl (Some true)). Qed.
