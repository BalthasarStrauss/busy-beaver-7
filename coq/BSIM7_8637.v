(* BSIM7_8637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101986913154164 ops=36192886 p=10 *)
Lemma bsim_8637_00 : halts (TM_from_str "1RB0RD_0RC1RA_1RD0LF_1LE0LG_1LF0LE_0RB1RD_---0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36192902). vm_cast_no_check (eq_refl (Some true)). Qed.
