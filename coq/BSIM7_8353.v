(* BSIM7_8353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33233063610166 ops=39208817 p=12 *)
Lemma bsim_8353_00 : halts (TM_from_str "1RB0RF_0LC0RA_1LD1LC_0LE0LC_1RA0LF_0LE1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39208833). vm_cast_no_check (eq_refl (Some true)). Qed.
