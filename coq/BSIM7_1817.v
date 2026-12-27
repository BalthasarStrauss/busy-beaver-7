(* BSIM7_1817.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54240443394 ops=26520930 p=12 *)
Lemma bsim_1817_00 : halts (TM_from_str "1RB0LE_1RC0LB_1LD0RA_0RF0LE_1LF1RC_1RG0LA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26520946). vm_cast_no_check (eq_refl (Some true)). Qed.
