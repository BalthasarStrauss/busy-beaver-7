(* BSIM7_7277.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66946269056139 ops=28746201 p=12 *)
Lemma bsim_7277_00 : halts (TM_from_str "1RB0LB_1LC1RD_1LA1LD_0RE0RF_0RA1LC_0RG1RE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28746217). vm_cast_no_check (eq_refl (Some true)). Qed.
