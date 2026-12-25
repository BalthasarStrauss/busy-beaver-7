(* BSIM7_1074.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1074) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58574070524 ops=20598156 p=6 *)
Lemma bsim_1074_00 : halts (TM_from_str "1RB0RB_0LC0RE_0RF1LD_0LE1LG_1LC1LB_0RA1RA_0LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20598172). vm_cast_no_check (eq_refl (Some true)). Qed.
