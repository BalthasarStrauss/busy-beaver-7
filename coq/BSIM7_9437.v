(* BSIM7_9437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=396271576245192 ops=42432579 p=10 *)
Lemma bsim_9437_00 : halts (TM_from_str "1RB0LF_0RC0LG_1RD0RB_1RE0RC_0LA---_1LA1LF_1LG1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42432595). vm_cast_no_check (eq_refl (Some true)). Qed.
