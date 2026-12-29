(* BSIM7_5756.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5756) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060032542 ops=88783930 p=9 *)
Lemma bsim_5756_00 : halts (TM_from_str "1RB0RE_1LC0RG_1LD1LC_1RA1LB_0LG0RF_1LD1RF_---0LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
