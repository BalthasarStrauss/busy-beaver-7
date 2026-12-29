(* BSIM7_11538.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11538) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60506228632751 ops=27777802 p=7 *)
Lemma bsim_11538_00 : halts (TM_from_str "1RB1RA_1LC1LE_---0RD_0RG1RE_1RF0LE_1LB1RC_1RA1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27777818). vm_cast_no_check (eq_refl (Some true)). Qed.
