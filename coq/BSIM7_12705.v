(* BSIM7_12705.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12705) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63065224890 ops=31033087 p=12 *)
Lemma bsim_12705_00 : halts (TM_from_str "1RB1LC_1LC---_0LE1RD_1RC1RE_0RD1LF_1LA0LG_1RC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31033103). vm_cast_no_check (eq_refl (Some true)). Qed.
