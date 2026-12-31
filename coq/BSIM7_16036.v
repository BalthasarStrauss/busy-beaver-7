(* BSIM7_16036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61850488582 ops=27897245 p=12 *)
Lemma bsim_16036_00 : halts (TM_from_str "1RB0RF_1LC1RB_0LG1RD_0LG0RE_1LF1RD_1LA1LE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27897261). vm_cast_no_check (eq_refl (Some true)). Qed.
