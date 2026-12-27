(* BSIM7_4242.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4242) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42401447646098 ops=31453436 p=10 *)
Lemma bsim_4242_00 : halts (TM_from_str "1RB1LE_1RC0LF_1RD0RB_1LE1RC_1LB0LA_0LG0LE_---1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31453452). vm_cast_no_check (eq_refl (Some true)). Qed.
