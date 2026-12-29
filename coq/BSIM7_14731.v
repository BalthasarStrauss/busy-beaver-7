(* BSIM7_14731.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14731) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12151449123707 ops=25846745 p=12 *)
Lemma bsim_14731_00 : halts (TM_from_str "1RB0LA_0RC0RD_0LC1LA_1RE1LG_1RF1LA_1LA0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25846761). vm_cast_no_check (eq_refl (Some true)). Qed.
