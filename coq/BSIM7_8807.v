(* BSIM7_8807.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8807) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34550644480 ops=40605276 p=5 *)
Lemma bsim_8807_00 : halts (TM_from_str "1RB0RA_1LC1RD_1LF0LD_1RA0LE_1RF1LB_0RD1LG_1LC---") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 40605292). vm_cast_no_check (eq_refl (Some true)). Qed.
