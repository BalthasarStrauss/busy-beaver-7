(* BSIM7_13184.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13184) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773965494928 ops=29471585 p=12 *)
Lemma bsim_13184_00 : halts (TM_from_str "1RB0LF_1LC0RG_0RD0LC_0LB1LE_0RA0RF_1RE---_0LF1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471601). vm_cast_no_check (eq_refl (Some true)). Qed.
