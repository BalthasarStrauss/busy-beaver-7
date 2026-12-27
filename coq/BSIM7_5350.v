(* BSIM7_5350.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5350) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26608063167172 ops=20841147 p=12 *)
Lemma bsim_5350_00 : halts (TM_from_str "1RB1LF_0RC1RE_1RD0LA_0RE0RG_0LF1RB_1LA1RC_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20841163). vm_cast_no_check (eq_refl (Some true)). Qed.
