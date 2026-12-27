(* BSIM7_11167.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11167) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737781989272 ops=44565001 p=10 *)
Lemma bsim_11167_00 : halts (TM_from_str "1RB0RF_1RC1RA_0LD1RB_1LE1RD_1LB0LD_1RD0RG_---0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44565017). vm_cast_no_check (eq_refl (Some true)). Qed.
