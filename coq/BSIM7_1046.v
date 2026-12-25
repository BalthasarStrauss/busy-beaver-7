(* BSIM7_1046.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1046) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=295959078665 ops=86371032 p=12 *)
Lemma bsim_1046_00 : halts (TM_from_str "1RB1LB_0LC1RC_1RD1LA_0RE1LA_1LC0RF_1LG1RF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86371048). vm_cast_no_check (eq_refl (Some true)). Qed.
