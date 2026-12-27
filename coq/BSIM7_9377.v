(* BSIM7_9377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112725528714716 ops=42124620 p=12 *)
Lemma bsim_9377_00 : halts (TM_from_str "1RB0RB_1RC1LE_1LD0RC_0LF1LB_1LD---_1RG1LG_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42124636). vm_cast_no_check (eq_refl (Some true)). Qed.
