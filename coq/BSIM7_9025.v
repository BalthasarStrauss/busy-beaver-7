(* BSIM7_9025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9025) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=280082850628203 ops=41391074 p=12 *)
Lemma bsim_9025_00 : halts (TM_from_str "1RB1LF_0RC1RD_1LA1RG_1RE0LD_1RC0RG_---1LB_1LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41391090). vm_cast_no_check (eq_refl (Some true)). Qed.
