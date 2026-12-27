(* BSIM7_7670.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7670) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148250788182 ops=27322556 p=12 *)
Lemma bsim_7670_00 : halts (TM_from_str "1RB1RA_1LB0LC_1LD1LE_0LE0LG_1LF0RA_1RC0RD_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27322572). vm_cast_no_check (eq_refl (Some true)). Qed.
