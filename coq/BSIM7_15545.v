(* BSIM7_15545.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15545) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29155551253 ops=21092913 p=12 *)
Lemma bsim_15545_00 : halts (TM_from_str "1RB0LC_0RC1RG_1RD1LE_1LA0LB_1RF1LE_---0RD_1RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21092929). vm_cast_no_check (eq_refl (Some true)). Qed.
