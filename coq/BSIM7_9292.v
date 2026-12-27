(* BSIM7_9292.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9292) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75945635446271 ops=41707325 p=4 *)
Lemma bsim_9292_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LD1LC_1LE0LB_1RA1LF_1LC1LG_1LD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 41707341). vm_cast_no_check (eq_refl (Some true)). Qed.
