(* BSIM7_11148.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11148) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42753204044238 ops=41322487 p=12 *)
Lemma bsim_11148_00 : halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_0RG1RE_0RC1RF_1RA0RC_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41322503). vm_cast_no_check (eq_refl (Some true)). Qed.
