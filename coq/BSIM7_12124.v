(* BSIM7_12124.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59005106721599 ops=25164539 p=10 *)
Lemma bsim_12124_00 : halts (TM_from_str "1RB0RG_1LC0LF_1RD0LC_1RE0RA_1LB0RF_1RA1LC_1RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25164555). vm_cast_no_check (eq_refl (Some true)). Qed.
