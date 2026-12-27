(* BSIM7_5358.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25588612038590 ops=21364546 p=12 *)
Lemma bsim_5358_00 : halts (TM_from_str "1RB1LF_1RC1RE_1LD0RG_---0LB_1LA0RC_0LA0LF_1RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21364562). vm_cast_no_check (eq_refl (Some true)). Qed.
