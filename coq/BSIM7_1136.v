(* BSIM7_1136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46714283664928 ops=21680894 p=12 *)
Lemma bsim_1136_00 : halts (TM_from_str "1RB---_1RC1LC_0RD0LE_0RE1RA_0LF0LB_1LF0LG_1RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21680910). vm_cast_no_check (eq_refl (Some true)). Qed.
