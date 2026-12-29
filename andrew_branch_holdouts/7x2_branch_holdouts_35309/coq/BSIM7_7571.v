(* BSIM7_7571.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7571) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8055912135959542 ops=385773990 p=12 *)
Lemma bsim_7571_00 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_0LB1RE_0LA0RG_1RD---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385774006). vm_cast_no_check (eq_refl (Some true)). Qed.
