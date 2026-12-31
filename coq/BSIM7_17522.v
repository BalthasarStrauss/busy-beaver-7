(* BSIM7_17522.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51793310822583 ops=24732342 p=12 *)
Lemma bsim_17522_00 : halts (TM_from_str "1RB1RD_1LC0LB_1RD1RA_1LB1RE_0RF0LB_1RC0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24732358). vm_cast_no_check (eq_refl (Some true)). Qed.
