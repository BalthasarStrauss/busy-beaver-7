(* BSIM7_1031.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1031) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=295246354790710 ops=77838892 p=12 *)
Lemma bsim_1031_00 : halts (TM_from_str "1RB0LB_1RC0LE_1LC0RD_1LA0LD_1LF0RA_1RC0LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 77838908). vm_cast_no_check (eq_refl (Some true)). Qed.
