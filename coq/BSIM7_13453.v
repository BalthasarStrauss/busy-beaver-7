(* BSIM7_13453.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13453) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30821435845015 ops=41514173 p=8 *)
Lemma bsim_13453_00 : halts (TM_from_str "1RB0LF_1LC1RG_0RA1LD_0RE0LF_---1RF_1RC1LF_1RE0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514189). vm_cast_no_check (eq_refl (Some true)). Qed.
