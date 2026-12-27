(* BSIM7_9293.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75945669452779 ops=41707325 p=4 *)
Lemma bsim_9293_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LF0RD_1RB1LE_1LC1LG_1LD0LB_1LF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 41707341). vm_cast_no_check (eq_refl (Some true)). Qed.
