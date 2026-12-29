(* BSIM7_14582.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14582) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110572622542614 ops=21451942 p=12 *)
Lemma bsim_14582_00 : halts (TM_from_str "1RB0RG_1LC0LB_1RE1RD_0LA1LB_0RF1RE_0RD1RC_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21451958). vm_cast_no_check (eq_refl (Some true)). Qed.
