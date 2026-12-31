(* BSIM7_16105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11765143210389 ops=20247367 p=12 *)
Lemma bsim_16105_00 : halts (TM_from_str "1RB0RE_1LC0LG_1RE1LD_0LC0LB_1LD0RF_1RE0RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20247383). vm_cast_no_check (eq_refl (Some true)). Qed.
