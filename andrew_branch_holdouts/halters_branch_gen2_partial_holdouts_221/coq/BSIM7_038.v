(* BSIM7_038.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 38) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1116850419 ops=243795 p=12 *)
Lemma bsim_038_00 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE0RG_1LF1LE_1RA0LE_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 243811). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1116850457 ops=243795 p=12 *)
Lemma bsim_038_01 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE1RG_1LF1LE_1RA0LE_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 243811). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1116850419 ops=243795 p=12 *)
Lemma bsim_038_02 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE1RG_1LF1LE_1RA0LE_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 243811). vm_cast_no_check (eq_refl (Some true)). Qed.
