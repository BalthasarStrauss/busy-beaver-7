(* BSIM7_7451.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7451) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33121405503768 ops=22384955 p=7 *)
Lemma bsim_7451_00 : halts (TM_from_str "1RB0LA_0LC0RD_1RG1LA_1LE1RE_1RF---_0RC1RE_1RA1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22384971). vm_cast_no_check (eq_refl (Some true)). Qed.
