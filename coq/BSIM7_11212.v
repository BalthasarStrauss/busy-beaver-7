(* BSIM7_11212.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11212) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=257570518143443 ops=46574514 p=10 *)
Lemma bsim_11212_00 : halts (TM_from_str "1RB1RG_1RC0RB_0LD1RF_1LE1LD_0LA0RA_---1RB_0LD0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46574530). vm_cast_no_check (eq_refl (Some true)). Qed.
