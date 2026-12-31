(* BSIM7_18751.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18751) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64010558926874 ops=24751677 p=12 *)
Lemma bsim_18751_00 : halts (TM_from_str "1RB---_1RC0LG_1RD0RE_1LE0RB_0RC0LF_1LA1LG_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24751693). vm_cast_no_check (eq_refl (Some true)). Qed.
