(* BSIM7_1078.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1078) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148643203864 ops=2173582 p=12 *)
Lemma bsim_1078_00 : halts (TM_from_str "1RB---_0RC1LF_1RD0RG_0RE0LE_1LF1RC_0LB0LF_0LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2173598). vm_cast_no_check (eq_refl (Some true)). Qed.
