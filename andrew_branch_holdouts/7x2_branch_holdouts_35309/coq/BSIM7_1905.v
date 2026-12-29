(* BSIM7_1905.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10144669734 ops=7539176 p=4 *)
Lemma bsim_1905_00 : halts (TM_from_str "1RB1RD_0RC0LF_0RD1RC_1LE1RG_1LB---_1LC0LF_1RA1RF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 7539192). vm_cast_no_check (eq_refl (Some true)). Qed.
