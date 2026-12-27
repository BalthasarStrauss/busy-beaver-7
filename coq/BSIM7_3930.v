(* BSIM7_3930.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3930) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115988360213197 ops=24348657 p=9 *)
Lemma bsim_3930_00 : halts (TM_from_str "1RB0RG_1RC1RE_0LD0RF_1RA1LE_1LC0LE_0RA0RA_1RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24348673). vm_cast_no_check (eq_refl (Some true)). Qed.
