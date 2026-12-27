(* BSIM7_2080.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2080) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91331473208 ops=29825236 p=12 *)
Lemma bsim_2080_00 : halts (TM_from_str "1RB1RF_0LC1RE_0LD1LC_1LE1LF_0RB0RG_1RA0RC_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29825252). vm_cast_no_check (eq_refl (Some true)). Qed.
