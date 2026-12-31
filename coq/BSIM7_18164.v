(* BSIM7_18164.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16012019483480 ops=21307533 p=7 *)
Lemma bsim_18164_00 : halts (TM_from_str "1RB---_1LC1LG_1LE0RD_1RC1RD_1LD1LF_1LB0LG_1RA1LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21307549). vm_cast_no_check (eq_refl (Some true)). Qed.
