(* BSIM7_15412.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15412) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31622697863178 ops=23646353 p=12 *)
Lemma bsim_15412_00 : halts (TM_from_str "1RB---_1LC0RE_1LE1RD_0LD0RC_1LF1LB_1LG0RD_1LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23646369). vm_cast_no_check (eq_refl (Some true)). Qed.
