(* BSIM7_13304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15527414987064 ops=21413548 p=12 *)
Lemma bsim_13304_00 : halts (TM_from_str "1RB0LC_1LC0RA_1RC0RD_1RF1LE_0LD0LE_1RA0RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21413564). vm_cast_no_check (eq_refl (Some true)). Qed.
