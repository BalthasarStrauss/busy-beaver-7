(* BSIM7_13099.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13099) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49834217977 ops=38621840 p=6 *)
Lemma bsim_13099_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA1RG_1LC1LE_0LF0LG_1RG---_0LB1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38621856). vm_cast_no_check (eq_refl (Some true)). Qed.
