(* BSIM7_4520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131854421976670 ops=20980970 p=12 *)
Lemma bsim_4520_00 : halts (TM_from_str "1RB0LA_0RC1RD_1LA0LA_0RE1RF_0LC0RB_1LC0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20980986). vm_cast_no_check (eq_refl (Some true)). Qed.
