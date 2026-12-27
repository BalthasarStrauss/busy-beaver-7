(* BSIM7_7643.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7643) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63529951492899 ops=26639358 p=12 *)
Lemma bsim_7643_00 : halts (TM_from_str "1RB0LE_1RC0RA_0RD0RF_1RE0LB_1LA0LE_0LG---_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26639374). vm_cast_no_check (eq_refl (Some true)). Qed.
