(* BSIM7_13907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19791301969231 ops=22977224 p=12 *)
Lemma bsim_13907_00 : halts (TM_from_str "1RB1LG_0RC0RB_0RD1RB_1LE---_1RE0LF_0LA1LF_1LF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22977240). vm_cast_no_check (eq_refl (Some true)). Qed.
