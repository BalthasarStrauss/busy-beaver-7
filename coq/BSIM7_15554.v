(* BSIM7_15554.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15554) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24323912360423 ops=22094873 p=12 *)
Lemma bsim_15554_00 : halts (TM_from_str "1RB0RD_1LC0RE_1LA0LD_0RE0LG_0RF1RB_1LB1RA_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22094889). vm_cast_no_check (eq_refl (Some true)). Qed.
