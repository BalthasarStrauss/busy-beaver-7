(* BSIM7_15480.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15480) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72585041023966 ops=22608268 p=12 *)
Lemma bsim_15480_00 : halts (TM_from_str "1RB1LB_1RC1RF_1LD0RA_1LB1LE_1RA1LD_0RG0LE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22608284). vm_cast_no_check (eq_refl (Some true)). Qed.
