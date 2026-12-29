(* BSIM7_3615.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42581599376383 ops=32412590 p=12 *)
Lemma bsim_3615_00 : halts (TM_from_str "1RB0LD_1RC1LF_0RD0RC_0LE1RC_1RF---_1LG0LA_0LB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32412606). vm_cast_no_check (eq_refl (Some true)). Qed.
