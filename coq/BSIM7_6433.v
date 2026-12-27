(* BSIM7_6433.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6433) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35822210845862 ops=27057129 p=7 *)
Lemma bsim_6433_00 : halts (TM_from_str "1RB1RF_0RC0RD_1LD0RA_1LE1LC_---1LF_1RA1RG_0LC0LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27057145). vm_cast_no_check (eq_refl (Some true)). Qed.
