(* BSIM7_11881.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63853104493311 ops=31914752 p=12 *)
Lemma bsim_11881_00 : halts (TM_from_str "1RB1RF_0LC0RD_1RE1LD_1LC0LD_0RA1RE_1RG0LB_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31914768). vm_cast_no_check (eq_refl (Some true)). Qed.
