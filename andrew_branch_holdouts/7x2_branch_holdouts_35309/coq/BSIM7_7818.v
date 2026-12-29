(* BSIM7_7818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19615646681115484 ops=484549625 p=12 *)
Lemma bsim_7818_00 : halts (TM_from_str "1RB1RF_1LC0RD_1LA0LC_0RE1RG_0LG0LB_0RB1RB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 484549641). vm_cast_no_check (eq_refl (Some true)). Qed.
