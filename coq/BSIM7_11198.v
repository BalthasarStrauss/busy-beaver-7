(* BSIM7_11198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145047027357 ops=46546600 p=12 *)
Lemma bsim_11198_00 : halts (TM_from_str "1RB0LF_0RC1LD_1LD1RC_0LE1LA_1RE0RC_1LG0LE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46546616). vm_cast_no_check (eq_refl (Some true)). Qed.
