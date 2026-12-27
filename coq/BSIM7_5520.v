(* BSIM7_5520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48452926158164 ops=20203743 p=7 *)
Lemma bsim_5520_00 : halts (TM_from_str "1RB0LC_1RC0RE_1LD1LG_0LE1LA_1LF0RG_0LB---_0LA0RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20203759). vm_cast_no_check (eq_refl (Some true)). Qed.
