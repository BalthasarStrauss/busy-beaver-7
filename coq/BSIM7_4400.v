(* BSIM7_4400.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7529867654547 ops=21242671 p=7 *)
Lemma bsim_4400_00 : halts (TM_from_str "1RB0LA_1LC0RA_1LE0RD_0LF1RC_1RD1LD_0LB0LG_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21242687). vm_cast_no_check (eq_refl (Some true)). Qed.
