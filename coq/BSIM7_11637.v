(* BSIM7_11637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131971638543 ops=42960434 p=10 *)
Lemma bsim_11637_00 : halts (TM_from_str "1RB0LE_1RC0RF_0RD0LF_1LE1RG_1LC---_1LC0LA_0RB0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42960450). vm_cast_no_check (eq_refl (Some true)). Qed.
