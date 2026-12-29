(* BSIM7_13872.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42647622636219 ops=20736212 p=12 *)
Lemma bsim_13872_00 : halts (TM_from_str "1RB0RA_1LC1LF_1RF1LD_0LE0LG_1RC0LA_---1RA_0RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20736228). vm_cast_no_check (eq_refl (Some true)). Qed.
