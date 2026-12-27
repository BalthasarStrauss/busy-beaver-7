(* BSIM7_1901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44800001638 ops=27485799 p=12 *)
Lemma bsim_1901_00 : halts (TM_from_str "1RB1LG_1RC0RF_1RD0LA_0LE0RC_1RF1LE_---1RA_0RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27485815). vm_cast_no_check (eq_refl (Some true)). Qed.
