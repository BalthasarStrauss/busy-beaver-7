(* BSIM7_3985.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3985) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75594940294 ops=37335595 p=6 *)
Lemma bsim_3985_00 : halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LE1RF_1LC---_0RA0RE_1RA1RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 37335611). vm_cast_no_check (eq_refl (Some true)). Qed.
