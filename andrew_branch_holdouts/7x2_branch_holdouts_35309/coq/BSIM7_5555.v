(* BSIM7_5555.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060084120 ops=88783883 p=9 *)
Lemma bsim_5555_00 : halts (TM_from_str "1RB0LC_1RC0RG_0RD1LC_1LE1LF_1LC---_1LA1RF_0LD0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783899). vm_cast_no_check (eq_refl (Some true)). Qed.
