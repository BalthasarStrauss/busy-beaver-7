(* BSIM7_2310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=342001734779014 ops=32212201 p=12 *)
Lemma bsim_2310_00 : halts (TM_from_str "1RB1LG_0RC1LF_0LD0RB_1RE---_1LF0RB_0LA1LE_1LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32212217). vm_cast_no_check (eq_refl (Some true)). Qed.
