(* BSIM7_13019.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13019) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76837120899743 ops=27711290 p=12 *)
Lemma bsim_13019_00 : halts (TM_from_str "1RB0RA_1LC0RF_1LD1LB_0LE0RG_0RA1LB_1RD1RA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27711306). vm_cast_no_check (eq_refl (Some true)). Qed.
