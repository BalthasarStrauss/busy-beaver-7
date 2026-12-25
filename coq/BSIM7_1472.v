(* BSIM7_1472.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1472) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13080319303482 ops=23929943 p=12 *)
Lemma bsim_1472_00 : halts (TM_from_str "1RB1RC_1LC0LC_1RD0LB_1RF0RE_0RA0RG_0RA1LB_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23929959). vm_cast_no_check (eq_refl (Some true)). Qed.
