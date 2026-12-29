(* BSIM7_13715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23236219204344 ops=20191607 p=12 *)
Lemma bsim_13715_00 : halts (TM_from_str "1RB0RA_1LC0RG_0RE0LD_1LC0LD_1LB1RF_1RC0RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20191623). vm_cast_no_check (eq_refl (Some true)). Qed.
