(* BSIM7_10373.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76625841963174 ops=44225710 p=7 *)
Lemma bsim_10373_00 : halts (TM_from_str "1RB1RA_1LC0LD_0RA0LB_0LC1RE_0RF---_1RG0RD_0RD1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44225726). vm_cast_no_check (eq_refl (Some true)). Qed.
