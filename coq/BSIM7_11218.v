(* BSIM7_11218.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11218) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118013381614485 ops=46580531 p=12 *)
Lemma bsim_11218_00 : halts (TM_from_str "1RB1LD_1LC0RD_0RF1RA_1RE0LD_1RC---_0LB0RG_1RC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46580547). vm_cast_no_check (eq_refl (Some true)). Qed.
