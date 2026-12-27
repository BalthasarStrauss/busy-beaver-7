(* BSIM7_11233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108445950287 ops=46642570 p=12 *)
Lemma bsim_11233_00 : halts (TM_from_str "1RB1LA_0LC0RF_0LG1LD_1RE0LC_---1RF_1RA0RC_1RF1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46642586). vm_cast_no_check (eq_refl (Some true)). Qed.
