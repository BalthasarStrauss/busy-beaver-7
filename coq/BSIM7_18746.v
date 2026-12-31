(* BSIM7_18746.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23630552453545 ops=24655514 p=12 *)
Lemma bsim_18746_00 : halts (TM_from_str "1RB0LF_0LC---_1LF0RD_1RE1RD_0RC0RA_1LG0LF_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24655530). vm_cast_no_check (eq_refl (Some true)). Qed.
