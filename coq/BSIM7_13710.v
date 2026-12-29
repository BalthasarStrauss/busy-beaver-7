(* BSIM7_13710.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13710) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7086929560115 ops=21242671 p=7 *)
Lemma bsim_13710_00 : halts (TM_from_str "1RB1RC_1LC0RA_1LE0RD_0LF1RC_1RA1LD_0LB0LG_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21242687). vm_cast_no_check (eq_refl (Some true)). Qed.
