(* BSIM7_14511.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63530648606899 ops=22239439 p=12 *)
Lemma bsim_14511_00 : halts (TM_from_str "1RB0RG_1RC0LB_0RD1RE_1LD1LB_1RA0RF_0RB0RD_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22239455). vm_cast_no_check (eq_refl (Some true)). Qed.
