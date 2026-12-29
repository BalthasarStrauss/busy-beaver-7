(* BSIM7_12907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109694603707799 ops=39092349 p=12 *)
Lemma bsim_12907_00 : halts (TM_from_str "1RB0LC_0RC0RB_1LD1LF_0LE0LB_1LA0LB_0LG---_0RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39092365). vm_cast_no_check (eq_refl (Some true)). Qed.
