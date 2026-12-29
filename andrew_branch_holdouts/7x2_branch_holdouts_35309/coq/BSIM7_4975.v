(* BSIM7_4975.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4975) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=190878460464966 ops=70448747 p=12 *)
Lemma bsim_4975_00 : halts (TM_from_str "1RB---_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1LE1LG_0LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70448763). vm_cast_no_check (eq_refl (Some true)). Qed.
