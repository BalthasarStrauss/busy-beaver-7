(* BSIM7_582.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 582) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=162552686656 ops=51898183 p=12 *)
Lemma bsim_582_00 : halts (TM_from_str "1RB0LE_1LC1RA_1RF1LD_0LE0LG_1LC1LF_1RB0RC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51898199). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108398250126 ops=51898183 p=12 *)
Lemma bsim_582_01 : halts (TM_from_str "1RB0LE_1LC1RA_1RF1LD_1RE0LG_0RF1LA_0LB0RC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51898199). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108410997078 ops=51898183 p=12 *)
Lemma bsim_582_02 : halts (TM_from_str "1RB0LE_1LC1RA_1RF1LD_1RE0LG_1LC1LA_0LB0RC_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51898199). vm_cast_no_check (eq_refl (Some true)). Qed.
