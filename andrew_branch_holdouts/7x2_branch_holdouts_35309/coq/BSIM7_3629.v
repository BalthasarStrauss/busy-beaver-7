(* BSIM7_3629.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37370920367 ops=32412975 p=12 *)
Lemma bsim_3629_00 : halts (TM_from_str "1RB---_0LC0LD_1LB1RC_1RE1LD_1RC1RF_1RG0RC_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32412991). vm_cast_no_check (eq_refl (Some true)). Qed.
