(* BSIM7_9317.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=308598307694 ops=41754161 p=12 *)
Lemma bsim_9317_00 : halts (TM_from_str "1RB1LE_0LC0RF_1RD1LC_0RA1RA_1RF0LA_1RG1RD_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41754177). vm_cast_no_check (eq_refl (Some true)). Qed.
