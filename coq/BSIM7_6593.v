(* BSIM7_6593.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6593) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13453237522799 ops=34445940 p=9 *)
Lemma bsim_6593_00 : halts (TM_from_str "1RB0RF_0RC1RB_1LD1RA_0LE1LD_1RA1LD_0RG1RC_---1RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 34445956). vm_cast_no_check (eq_refl (Some true)). Qed.
