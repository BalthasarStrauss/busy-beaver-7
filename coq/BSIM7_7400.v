(* BSIM7_7400.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7308400452065 ops=21242671 p=7 *)
Lemma bsim_7400_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LE0RD_0LF1RC_1RA1LD_0LB0LG_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21242687). vm_cast_no_check (eq_refl (Some true)). Qed.
