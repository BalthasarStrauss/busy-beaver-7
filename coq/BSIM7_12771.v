(* BSIM7_12771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790686837770 ops=20760785 p=12 *)
Lemma bsim_12771_00 : halts (TM_from_str "1RB0LA_1RC1RG_1RD1RC_0RE1LB_0LF1RE_1LA0RB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760801). vm_cast_no_check (eq_refl (Some true)). Qed.
