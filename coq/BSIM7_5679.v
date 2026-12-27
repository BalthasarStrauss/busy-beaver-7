(* BSIM7_5679.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5679) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63375447700 ops=35935393 p=6 *)
Lemma bsim_5679_00 : halts (TM_from_str "1RB1RE_1LC1LD_1LD0LC_0RE0RG_1RA1RF_0RE0RD_---0LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 35935409). vm_cast_no_check (eq_refl (Some true)). Qed.
