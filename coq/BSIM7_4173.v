(* BSIM7_4173.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2022589231486 ops=22090462 p=4 *)
Lemma bsim_4173_00 : halts (TM_from_str "1RB1RF_0LC1LB_1LD1LB_1RD0RE_0RA0LG_0RA0LD_1LE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 22090478). vm_cast_no_check (eq_refl (Some true)). Qed.
