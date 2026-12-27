(* BSIM7_6411.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6411) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19745350588 ops=24486710 p=6 *)
Lemma bsim_6411_00 : halts (TM_from_str "1RB0RE_0LC0RF_1LE1LD_0LE0LB_1RA0LF_0RB0LG_---1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24486726). vm_cast_no_check (eq_refl (Some true)). Qed.
