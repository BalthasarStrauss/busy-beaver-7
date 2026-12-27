(* BSIM7_7911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65613527388 ops=33822871 p=6 *)
Lemma bsim_7911_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA---_1RA0RG_1RA0RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 33822887). vm_cast_no_check (eq_refl (Some true)). Qed.
