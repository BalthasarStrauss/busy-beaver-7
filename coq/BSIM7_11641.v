(* BSIM7_11641.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92003509574196 ops=44303599 p=6 *)
Lemma bsim_11641_00 : halts (TM_from_str "1RB1LA_1RC0LB_0RD0RB_1RE1RG_0RF0RE_1LF1RA_---0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44303615). vm_cast_no_check (eq_refl (Some true)). Qed.
