(* BSIM7_11820.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11820) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31773460931733 ops=26604920 p=8 *)
Lemma bsim_11820_00 : halts (TM_from_str "1RB1RB_1RC0RE_1RD0RG_1LE0LD_0RF1LD_0RA1RF_---0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26604936). vm_cast_no_check (eq_refl (Some true)). Qed.
