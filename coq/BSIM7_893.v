(* BSIM7_893.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 893) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74534158964609 ops=34339746 p=12 *)
Lemma bsim_893_00 : halts (TM_from_str "1RB1LC_1LA1RE_0LD0LG_1RE1LE_1LF0RB_---1LA_0LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34339762). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=64758849565229 ops=34483209 p=4 *)
Lemma bsim_893_01 : halts (TM_from_str "1RB0RA_1LC0RA_0LD1LC_1LE0LB_1RA0LF_1RB0LG_0RD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 34483225). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=64758849534911 ops=34483209 p=4 *)
Lemma bsim_893_02 : halts (TM_from_str "1RB0RA_1LC0RA_0LD1LC_1LE0LB_1RB0LF_1RB1LG_1RB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 34483225). vm_cast_no_check (eq_refl (Some true)). Qed.
