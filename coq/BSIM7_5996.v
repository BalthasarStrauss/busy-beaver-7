(* BSIM7_5996.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5996) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74749510517 ops=32425225 p=12 *)
Lemma bsim_5996_00 : halts (TM_from_str "1RB0RB_0RC1RG_1LC1RD_0LG0LE_1RF1LE_---1RB_0RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32425241). vm_cast_no_check (eq_refl (Some true)). Qed.
