(* BSIM7_14807.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14807) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=317639910830 ops=25926424 p=2 *)
Lemma bsim_14807_00 : halts (TM_from_str "1RB---_0LC0RB_0RE0LD_1LC1LA_1RB1RF_1LG1LD_1LC0LF") c0.
Proof. apply (accel_halts _ 2 (N.to_nat 200000) 25926440). vm_cast_no_check (eq_refl (Some true)). Qed.
