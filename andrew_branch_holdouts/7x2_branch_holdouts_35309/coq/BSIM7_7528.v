(* BSIM7_7528.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7528) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20139779192816217 ops=378946206 p=12 *)
Lemma bsim_7528_00 : halts (TM_from_str "1RB1RC_1LA0RA_0RG1RD_1RE0LG_1LF0LB_0RE0LF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 378946222). vm_cast_no_check (eq_refl (Some true)). Qed.
