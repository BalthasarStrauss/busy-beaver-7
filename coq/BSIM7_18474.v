(* BSIM7_18474.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18474) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80141462448735 ops=23415651 p=8 *)
Lemma bsim_18474_00 : halts (TM_from_str "1RB0RD_1LC0RG_1RA0LB_0LE1RD_1RF0RA_1RC---_1LB1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23415667). vm_cast_no_check (eq_refl (Some true)). Qed.
