(* BSIM7_4315.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4315) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45946587944484 ops=25427917 p=12 *)
Lemma bsim_4315_00 : halts (TM_from_str "1RB0RC_1RC0LB_1LD1RE_---1LB_0RA1RF_0RG1LC_1RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25427933). vm_cast_no_check (eq_refl (Some true)). Qed.
