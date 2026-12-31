(* BSIM7_18482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100930613561 ops=20333975 p=12 *)
Lemma bsim_18482_00 : halts (TM_from_str "1RB0RG_0RC0RF_0LD1LD_1LE---_0LF1LB_0RA0LG_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20333991). vm_cast_no_check (eq_refl (Some true)). Qed.
