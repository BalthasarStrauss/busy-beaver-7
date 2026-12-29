(* BSIM7_12728.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91623452604809 ops=34103007 p=7 *)
Lemma bsim_12728_00 : halts (TM_from_str "1RB1RE_1LC0RB_1RA0LD_0LE1LG_0RF1LB_0LB0LE_0RE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.
