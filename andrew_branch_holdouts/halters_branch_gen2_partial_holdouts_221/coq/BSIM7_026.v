(* BSIM7_026.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 26) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=901831250 ops=213246 p=12 *)
Lemma bsim_026_00 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE1LG_1LF1LE_1RA0LE_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 213262). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=901831250 ops=213246 p=12 *)
Lemma bsim_026_01 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE1LG_1LF1LE_1RA0LE_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 213262). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=901831250 ops=213246 p=12 *)
Lemma bsim_026_02 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE1LG_1LF1LE_1RA0LE_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 213262). vm_cast_no_check (eq_refl (Some true)). Qed.
