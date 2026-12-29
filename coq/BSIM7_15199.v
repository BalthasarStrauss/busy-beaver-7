(* BSIM7_15199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10967311894814 ops=20715224 p=10 *)
Lemma bsim_15199_00 : halts (TM_from_str "1RB1LF_1RC1LA_0RD1RA_1RE0RC_0LA---_0LG0LB_1LE0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20715240). vm_cast_no_check (eq_refl (Some true)). Qed.
