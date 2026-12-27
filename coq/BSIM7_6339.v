(* BSIM7_6339.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6339) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76627512507297 ops=32948733 p=12 *)
Lemma bsim_6339_00 : halts (TM_from_str "1RB0LC_1RC1LE_1LD0RG_---1LB_0RE0LF_1RC0LA_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32948749). vm_cast_no_check (eq_refl (Some true)). Qed.
