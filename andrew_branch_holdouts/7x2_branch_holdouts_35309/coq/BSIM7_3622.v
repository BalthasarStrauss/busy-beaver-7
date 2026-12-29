(* BSIM7_3622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56775425711019 ops=32412590 p=12 *)
Lemma bsim_3622_00 : halts (TM_from_str "1RB0LD_1RC1LF_0RD0RC_1LE1RC_0RB---_1RG0LA_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32412606). vm_cast_no_check (eq_refl (Some true)). Qed.
