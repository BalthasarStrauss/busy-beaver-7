(* BSIM7_7548.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157300602438 ops=24203317 p=12 *)
Lemma bsim_7548_00 : halts (TM_from_str "1RB0RD_1LC1RF_1LE0RA_0LE0LF_0RB0LG_1RB1RC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24203333). vm_cast_no_check (eq_refl (Some true)). Qed.
