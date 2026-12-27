(* BSIM7_10418.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10418) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100330980632 ops=44490330 p=12 *)
Lemma bsim_10418_00 : halts (TM_from_str "1RB1RF_0LC1RE_0LD1LC_0RA1LB_0RA1RE_1LG0LB_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44490346). vm_cast_no_check (eq_refl (Some true)). Qed.
