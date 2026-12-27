(* BSIM7_9926.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9926) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=387028319473948 ops=43361855 p=8 *)
Lemma bsim_9926_00 : halts (TM_from_str "1RB1RA_1LC0RB_1RA1RD_1LB1RE_1LF0LF_0LG1LF_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43361871). vm_cast_no_check (eq_refl (Some true)). Qed.
