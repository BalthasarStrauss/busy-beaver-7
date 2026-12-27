(* BSIM7_8079.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8079) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=168805671228826 ops=32944777 p=12 *)
Lemma bsim_8079_00 : halts (TM_from_str "1RB0RA_1LC1LB_1RA0LD_0LE1LC_1RF1LG_1LB---_0RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32944793). vm_cast_no_check (eq_refl (Some true)). Qed.
