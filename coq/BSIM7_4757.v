(* BSIM7_4757.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4757) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10483179965864 ops=21471850 p=12 *)
Lemma bsim_4757_00 : halts (TM_from_str "1RB1LA_0LC1RG_1RE1RD_0RC---_1RF0LB_1LG0LF_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21471866). vm_cast_no_check (eq_refl (Some true)). Qed.
