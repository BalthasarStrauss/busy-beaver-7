(* BSIM7_3344.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61793799234554 ops=38290085 p=6 *)
Lemma bsim_3344_00 : halts (TM_from_str "1RB---_1RC0RA_0RD0RA_1RE0RG_1LF0RB_1LD0LF_0LB0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38290101). vm_cast_no_check (eq_refl (Some true)). Qed.
