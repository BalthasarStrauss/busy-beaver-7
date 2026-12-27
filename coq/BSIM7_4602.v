(* BSIM7_4602.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4602) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42401417717836 ops=31453436 p=10 *)
Lemma bsim_4602_00 : halts (TM_from_str "1RB1LF_1RC0LG_1RD0RB_1LE1RC_---0LA_1LB0LA_1LE0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31453452). vm_cast_no_check (eq_refl (Some true)). Qed.
