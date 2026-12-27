(* BSIM7_2764.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2764) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56044837450 ops=32412975 p=12 *)
Lemma bsim_2764_00 : halts (TM_from_str "1RB1RC_0LA0LD_1LB0RB_1RE1LD_1RC1RF_1RG0RC_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32412991). vm_cast_no_check (eq_refl (Some true)). Qed.
