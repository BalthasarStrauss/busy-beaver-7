(* BSIM7_12527.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=51396471039 ops=32447980 p=12 *)
Lemma bsim_12527_00 : ~ halts (TM_from_str "1RB1LC_0RC0RF_1RD0LA_1LE1RC_---0LB_1LF0LG_1LE0LC") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 32447996). vm_cast_no_check (eq_refl (Some false)). Qed.
