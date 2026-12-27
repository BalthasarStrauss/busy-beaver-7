(* BSIM7_4496.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4496) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18326064151105 ops=34370236 p=12 *)
Lemma bsim_4496_00 : halts (TM_from_str "1RB1RD_1LC0RA_0LD0LB_0RE1RF_1LA0LE_0RG---_0RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34370252). vm_cast_no_check (eq_refl (Some true)). Qed.
