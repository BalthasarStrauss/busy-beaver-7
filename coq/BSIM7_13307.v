(* BSIM7_13307.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13307) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118767788243924 ops=21779419 p=12 *)
Lemma bsim_13307_00 : halts (TM_from_str "1RB1RF_0LC0LE_1LD1LC_1LA0LB_---1LF_1RA1LG_1RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21779435). vm_cast_no_check (eq_refl (Some true)). Qed.
