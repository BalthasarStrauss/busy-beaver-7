(* BSIM7_14463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23607528029409 ops=24775626 p=12 *)
Lemma bsim_14463_00 : halts (TM_from_str "1RB1LE_0RC0RG_0LD0RA_1RE1LF_1RC---_0LG1LF_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24775642). vm_cast_no_check (eq_refl (Some true)). Qed.
