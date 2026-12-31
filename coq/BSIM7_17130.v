(* BSIM7_17130.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17130) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18372687233828 ops=21197118 p=12 *)
Lemma bsim_17130_00 : halts (TM_from_str "1RB0RB_1LC1RG_0LA1LD_1RE0LD_0RC1RF_1LB0RB_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21197134). vm_cast_no_check (eq_refl (Some true)). Qed.
