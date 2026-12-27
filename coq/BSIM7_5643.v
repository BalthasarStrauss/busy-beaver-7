(* BSIM7_5643.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5643) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116202935619 ops=35465323 p=6 *)
Lemma bsim_5643_00 : halts (TM_from_str "1RB1RF_1RC1RG_1RD0LE_1LE0RB_0LF0RA_1LC0LD_0RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 35465339). vm_cast_no_check (eq_refl (Some true)). Qed.
