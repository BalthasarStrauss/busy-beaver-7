(* BSIM7_17732.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17732) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913874418589 ops=23298342 p=12 *)
Lemma bsim_17732_00 : halts (TM_from_str "1RB0RA_1LC0LE_1RA1LD_1LE1LG_1RF0RC_---1LG_0LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23298358). vm_cast_no_check (eq_refl (Some true)). Qed.
