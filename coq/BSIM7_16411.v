(* BSIM7_16411.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16411) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4010114041938 ops=21703016 p=7 *)
Lemma bsim_16411_00 : halts (TM_from_str "1RB1RA_0LC0RA_0RA1LD_1LE0LF_1RA0LB_1LE1LG_---0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21703032). vm_cast_no_check (eq_refl (Some true)). Qed.
