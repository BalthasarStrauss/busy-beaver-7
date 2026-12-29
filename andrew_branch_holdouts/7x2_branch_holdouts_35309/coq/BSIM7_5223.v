(* BSIM7_5223.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5223) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148140684622 ops=87855047 p=10 *)
Lemma bsim_5223_00 : halts (TM_from_str "1RB0RD_1RC1RF_1LD1RG_1LE1RD_0LG0LB_1RA1LF_---0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855063). vm_cast_no_check (eq_refl (Some true)). Qed.
