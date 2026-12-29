(* BSIM7_12891.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40567187295625 ops=35938790 p=12 *)
Lemma bsim_12891_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LG0LE_1RE1LF_---0RC_1LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35938806). vm_cast_no_check (eq_refl (Some true)). Qed.
