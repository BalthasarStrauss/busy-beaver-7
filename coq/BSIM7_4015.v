(* BSIM7_4015.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4015) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127245768120454 ops=20760785 p=12 *)
Lemma bsim_4015_00 : halts (TM_from_str "1RB0LA_1RC1RE_1RD1RC_1LB1RG_---0RF_0LG1RF_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760801). vm_cast_no_check (eq_refl (Some true)). Qed.
