(* BSIM7_2598.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16313111616904 ops=28696405 p=12 *)
Lemma bsim_2598_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD1RA_1LA0LG_0RC1RF_0RC---_0LG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28696421). vm_cast_no_check (eq_refl (Some true)). Qed.
