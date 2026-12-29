(* BSIM7_1531.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1531) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1005317752926 ops=2769603 p=12 *)
Lemma bsim_1531_00 : halts (TM_from_str "1RB1RD_1RC0LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2769619). vm_cast_no_check (eq_refl (Some true)). Qed.
