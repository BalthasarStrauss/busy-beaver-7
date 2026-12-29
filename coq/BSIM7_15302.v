(* BSIM7_15302.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15302) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23845784166718 ops=21367528 p=12 *)
Lemma bsim_15302_00 : halts (TM_from_str "1RB1LC_0LC1RD_0LE1LA_1RA0RD_0LA0LF_1LG0LD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21367544). vm_cast_no_check (eq_refl (Some true)). Qed.
