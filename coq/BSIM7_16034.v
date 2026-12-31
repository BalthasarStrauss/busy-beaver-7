(* BSIM7_16034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82462711946 ops=27892077 p=12 *)
Lemma bsim_16034_00 : halts (TM_from_str "1RB1RD_1LC0LA_0LD1LC_1RA1LE_0RF0RC_---1RG_0RF1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27892093). vm_cast_no_check (eq_refl (Some true)). Qed.
