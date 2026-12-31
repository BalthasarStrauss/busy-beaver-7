(* BSIM7_15805.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15805) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=317639910827 ops=25926424 p=2 *)
Lemma bsim_15805_00 : halts (TM_from_str "1RB0RD_0LC0RE_1LG1LD_1RA1RE_1RB1RF_1LG---_0RB0LG") c0.
Proof. apply (accel_halts _ 2 (N.to_nat 200000) 25926440). vm_cast_no_check (eq_refl (Some true)). Qed.
