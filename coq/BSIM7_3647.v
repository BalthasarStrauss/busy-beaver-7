(* BSIM7_3647.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=227204272406002 ops=40038593 p=12 *)
Lemma bsim_3647_00 : halts (TM_from_str "1RB0LE_1LC1LA_1LA0LD_1LC1LG_1RF---_1RG0LB_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40038609). vm_cast_no_check (eq_refl (Some true)). Qed.
