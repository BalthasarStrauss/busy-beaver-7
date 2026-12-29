(* BSIM7_1987.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1987) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3016141528542 ops=8084793 p=12 *)
Lemma bsim_1987_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE---_0LA1LE_1RE0LG_0LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8084809). vm_cast_no_check (eq_refl (Some true)). Qed.
