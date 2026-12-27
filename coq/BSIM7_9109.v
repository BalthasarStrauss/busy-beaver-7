(* BSIM7_9109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23304096515572 ops=25551542 p=8 *)
Lemma bsim_9109_00 : halts (TM_from_str "1RB1LF_1LC0RG_1LA0LD_1RE1LC_1RA---_0RC1LD_0RB1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25551558). vm_cast_no_check (eq_refl (Some true)). Qed.
