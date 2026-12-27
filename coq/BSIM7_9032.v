(* BSIM7_9032.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9032) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84828340423 ops=41404907 p=12 *)
Lemma bsim_9032_00 : halts (TM_from_str "1RB0LE_0LC0RG_---1RD_0LE1LE_1RF1LD_0RA0RB_1RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41404923). vm_cast_no_check (eq_refl (Some true)). Qed.
