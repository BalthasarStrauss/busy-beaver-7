(* BSIM7_10157.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672572600103 ops=34103007 p=7 *)
Lemma bsim_10157_00 : halts (TM_from_str "1RB1RE_1LC0RB_1RA0LD_0LE1LG_0RF1LB_0LG0LB_1LC---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.
