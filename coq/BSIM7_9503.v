(* BSIM7_9503.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74227288956329 ops=42598058 p=12 *)
Lemma bsim_9503_00 : halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1LA1RE_0RF0RD_0RG1LG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42598074). vm_cast_no_check (eq_refl (Some true)). Qed.
