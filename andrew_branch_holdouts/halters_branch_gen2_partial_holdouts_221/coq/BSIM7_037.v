(* BSIM7_037.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 37) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=905832496 ops=214556 p=12 *)
Lemma bsim_037_00 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE0RG_1LF1LE_1RA0LE_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 214572). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=905832498 ops=214556 p=12 *)
Lemma bsim_037_01 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE1RG_1LF1LE_1RA0LE_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 214572). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1009480314 ops=229277 p=12 *)
Lemma bsim_037_02 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE1LG_1LF1LE_1RA0LE_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 229293). vm_cast_no_check (eq_refl (Some true)). Qed.
