(* BSIM7_14766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31735701946 ops=22352502 p=3 *)
Lemma bsim_14766_00 : halts (TM_from_str "1RB0LE_1RC1LA_1LD0RA_1RE0LC_0LC0RF_1RD0RG_1LA---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 22352518). vm_cast_no_check (eq_refl (Some true)). Qed.
