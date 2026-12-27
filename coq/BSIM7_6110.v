(* BSIM7_6110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37154655026250 ops=23280667 p=12 *)
Lemma bsim_6110_00 : halts (TM_from_str "1RB---_0RC0RB_1RD0LG_0RE1RA_1RF0LC_1LC1LB_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23280683). vm_cast_no_check (eq_refl (Some true)). Qed.
