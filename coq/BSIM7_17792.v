(* BSIM7_17792.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17792) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142215886876894 ops=20760785 p=12 *)
Lemma bsim_17792_00 : halts (TM_from_str "1RB1LB_1RC1RG_1RD1RC_0RE1RF_0LF1RE_1LG0RB_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760801). vm_cast_no_check (eq_refl (Some true)). Qed.
