(* BSIM7_6993.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6993) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=4060543980595 ops=28997264 p=10 *)
Lemma bsim_6993_00 : ~ halts (TM_from_str "1RB0LF_1RC1LD_0RD0RC_0LE0LG_0LA---_1LB1RF_1LG1LF") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 28997280). vm_cast_no_check (eq_refl (Some false)). Qed.
