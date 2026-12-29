(* BSIM7_13709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32025710164225 ops=21233727 p=7 *)
Lemma bsim_13709_00 : halts (TM_from_str "1RB0LG_1RC0RB_1LD1RB_1LF1LE_0LA1LD_1RE1LB_---0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21233743). vm_cast_no_check (eq_refl (Some true)). Qed.
