(* BSIM7_10348.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=857645690538376 ops=44080901 p=12 *)
Lemma bsim_10348_00 : halts (TM_from_str "1RB1LF_0LC1RD_0RA1LB_1LE1LD_1RG0LA_0LE---_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44080917). vm_cast_no_check (eq_refl (Some true)). Qed.
