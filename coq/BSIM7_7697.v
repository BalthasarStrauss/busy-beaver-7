(* BSIM7_7697.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7697) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70350382347350 ops=28168064 p=12 *)
Lemma bsim_7697_00 : halts (TM_from_str "1RB---_1RC0LB_0RD0RG_0RE1RF_1LE1LB_1RG1RD_1RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28168080). vm_cast_no_check (eq_refl (Some true)). Qed.
