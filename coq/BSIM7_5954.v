(* BSIM7_5954.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1613361496460 ops=26121454 p=12 *)
Lemma bsim_5954_00 : halts (TM_from_str "1RB1LA_1LC0LF_1RE1LD_0LB0LG_1RA0RA_---1RC_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26121470). vm_cast_no_check (eq_refl (Some true)). Qed.
