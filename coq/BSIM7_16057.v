(* BSIM7_16057.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16057) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=620251550630 ops=21384510 p=8 *)
Lemma bsim_16057_00 : halts (TM_from_str "1RB0RA_1LC0RF_1LA0LD_1LE0LG_0LC0LB_1RA1LC_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21384526). vm_cast_no_check (eq_refl (Some true)). Qed.
