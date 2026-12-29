(* BSIM7_5063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=395638189519228 ops=70668038 p=12 *)
Lemma bsim_5063_00 : halts (TM_from_str "1RB1LC_1LC0LF_1RD0LC_1RE---_0LA0LB_1RA1RG_0RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70668054). vm_cast_no_check (eq_refl (Some true)). Qed.
