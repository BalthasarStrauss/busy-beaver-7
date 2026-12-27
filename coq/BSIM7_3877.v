(* BSIM7_3877.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3877) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34374112732673 ops=33447422 p=12 *)
Lemma bsim_3877_00 : halts (TM_from_str "1RB1RC_1LA1RB_0RB0RD_1LE0RA_0LF---_1LG0RD_0RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33447438). vm_cast_no_check (eq_refl (Some true)). Qed.
