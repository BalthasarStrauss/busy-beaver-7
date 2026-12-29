(* BSIM7_13279.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42753204044114 ops=41322483 p=12 *)
Lemma bsim_13279_00 : halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_0RG1RE_0RC1RF_1RA0RC_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41322499). vm_cast_no_check (eq_refl (Some true)). Qed.
