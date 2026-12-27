(* BSIM7_10775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65096774543517 ops=45224085 p=12 *)
Lemma bsim_10775_00 : halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_0LE0LC_0RA1RA_1RA0RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45224101). vm_cast_no_check (eq_refl (Some true)). Qed.
