(* BSIM7_13377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=243654056635 ops=29230039 p=10 *)
Lemma bsim_13377_00 : halts (TM_from_str "1RB1LA_1RC1LC_1RD0LG_0RE1RF_1LC0RC_1RE---_0LB0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29230055). vm_cast_no_check (eq_refl (Some true)). Qed.
