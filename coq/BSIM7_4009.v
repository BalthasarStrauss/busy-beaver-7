(* BSIM7_4009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68719508305 ops=16777274 p=12 *)
Lemma bsim_4009_00 : halts (TM_from_str "1RB0LG_1LC1LF_1RD1LB_0LC0RE_0RC0RD_0LG---_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 16777290). vm_cast_no_check (eq_refl (Some true)). Qed.
