(* BSIM7_9438.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=396271576245332 ops=42432579 p=10 *)
Lemma bsim_9438_00 : halts (TM_from_str "1RB0LG_0RC0LF_1RD0RB_1RE0RC_1LC---_1LF1RA_1LA1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42432595). vm_cast_no_check (eq_refl (Some true)). Qed.
