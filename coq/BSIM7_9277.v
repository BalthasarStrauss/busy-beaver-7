(* BSIM7_9277.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137674409007171 ops=41606322 p=12 *)
Lemma bsim_9277_00 : halts (TM_from_str "1RB0LG_0RC1RB_1RD0RC_0RE0LB_1RF---_1LG1RF_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41606338). vm_cast_no_check (eq_refl (Some true)). Qed.
