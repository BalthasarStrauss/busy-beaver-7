(* BSIM7_17899.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17899) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30337038583196 ops=20739261 p=12 *)
Lemma bsim_17899_00 : halts (TM_from_str "1RB0RF_1LC0LC_1LD1LC_0RE1LA_---1RA_1RG1LD_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20739277). vm_cast_no_check (eq_refl (Some true)). Qed.
