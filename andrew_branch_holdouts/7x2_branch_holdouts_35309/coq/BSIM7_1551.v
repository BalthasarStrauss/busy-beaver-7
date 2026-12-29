(* BSIM7_1551.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1551) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=442745801701 ops=2925937 p=10 *)
Lemma bsim_1551_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RA1LD_0LE1LE_1LF0RG_1LC0LB_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 2925953). vm_cast_no_check (eq_refl (Some true)). Qed.
