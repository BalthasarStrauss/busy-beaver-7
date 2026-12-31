(* BSIM7_16731.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16731) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66896593628642 ops=21282321 p=12 *)
Lemma bsim_16731_00 : halts (TM_from_str "1RB0LG_1LC0LF_1RE1LD_0LB1LG_1LA0RE_1LB0RC_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21282337). vm_cast_no_check (eq_refl (Some true)). Qed.
