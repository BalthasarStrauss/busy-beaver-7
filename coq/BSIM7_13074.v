(* BSIM7_13074.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13074) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47170190863550 ops=34688849 p=12 *)
Lemma bsim_13074_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LC0LB_1LF0LC_0RB1LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34688865). vm_cast_no_check (eq_refl (Some true)). Qed.
