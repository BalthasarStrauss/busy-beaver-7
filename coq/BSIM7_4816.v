(* BSIM7_4816.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4816) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80122519541749 ops=28356744 p=8 *)
Lemma bsim_4816_00 : halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1LE0LD_0LF0LD_0RA0LE_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28356760). vm_cast_no_check (eq_refl (Some true)). Qed.
