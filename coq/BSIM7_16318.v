(* BSIM7_16318.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16318) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16108526707254 ops=21299851 p=12 *)
Lemma bsim_16318_00 : halts (TM_from_str "1RB1LB_0RC1RE_1RD0RC_0LE1RB_1RC1RF_1LG---_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21299867). vm_cast_no_check (eq_refl (Some true)). Qed.
