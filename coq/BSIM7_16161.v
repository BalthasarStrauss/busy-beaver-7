(* BSIM7_16161.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12116637607447 ops=20623338 p=12 *)
Lemma bsim_16161_00 : halts (TM_from_str "1RB1RF_0RC0LF_1LD1RF_0LE0RG_---1LB_1RD1LG_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20623354). vm_cast_no_check (eq_refl (Some true)). Qed.
