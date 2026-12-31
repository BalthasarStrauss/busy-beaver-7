(* BSIM7_18513.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=162127378016978 ops=23437486 p=8 *)
Lemma bsim_18513_00 : halts (TM_from_str "1RB0LC_1LA1RD_1LA1LF_1RE0RG_1LE0RA_1RD1RA_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23437502). vm_cast_no_check (eq_refl (Some true)). Qed.
