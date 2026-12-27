(* BSIM7_10310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68826399004272 ops=44006436 p=12 *)
Lemma bsim_10310_00 : halts (TM_from_str "1RB---_1RC0RC_0RD0RF_1LE0RA_0LF1LC_1RB0LG_1LF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44006452). vm_cast_no_check (eq_refl (Some true)). Qed.
