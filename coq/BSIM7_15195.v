(* BSIM7_15195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120841696661425 ops=20180632 p=8 *)
Lemma bsim_15195_00 : halts (TM_from_str "1RB1LA_0RC0LE_1LD---_0RA1RA_1RD1LF_0RG0LB_1LE1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20180648). vm_cast_no_check (eq_refl (Some true)). Qed.
