(* BSIM7_2747.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2747) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37886598770 ops=22012107 p=12 *)
Lemma bsim_2747_00 : halts (TM_from_str "1RB---_1LC0RD_1LD1LB_1RE1RB_1LG1RF_1RD1RE_0RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22012123). vm_cast_no_check (eq_refl (Some true)). Qed.
