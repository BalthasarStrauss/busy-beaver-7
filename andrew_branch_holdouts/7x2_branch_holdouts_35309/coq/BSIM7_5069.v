(* BSIM7_5069.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5069) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=600040449886042 ops=71059116 p=12 *)
Lemma bsim_5069_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LC0RA_0RF1LA_0LG1RD_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71059132). vm_cast_no_check (eq_refl (Some true)). Qed.
