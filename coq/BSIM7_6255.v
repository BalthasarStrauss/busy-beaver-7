(* BSIM7_6255.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26931370177307 ops=20199309 p=12 *)
Lemma bsim_6255_00 : halts (TM_from_str "1RB1LD_0LC0RD_0LD1LB_1LE1RF_1LA1LG_0RA0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20199325). vm_cast_no_check (eq_refl (Some true)). Qed.
