(* BSIM7_7953.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61200064321948 ops=34624166 p=12 *)
Lemma bsim_7953_00 : halts (TM_from_str "1RB1LG_1LC0RF_0LD0LC_1RE0LA_0RA---_0RC1LF_1RD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34624182). vm_cast_no_check (eq_refl (Some true)). Qed.
