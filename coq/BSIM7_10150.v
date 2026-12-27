(* BSIM7_10150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38311924026021 ops=33056545 p=12 *)
Lemma bsim_10150_00 : halts (TM_from_str "1RB0RA_1RC1RA_0LD1LC_1LF1LE_1LG1LC_0RB0LA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33056561). vm_cast_no_check (eq_refl (Some true)). Qed.
