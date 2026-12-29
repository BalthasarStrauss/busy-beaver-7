(* BSIM7_13340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30328572002037 ops=24142534 p=9 *)
Lemma bsim_13340_00 : halts (TM_from_str "1RB0RG_1RC0RF_1LD0LC_1RC0LE_0RA0LD_1LA1RA_1RC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24142550). vm_cast_no_check (eq_refl (Some true)). Qed.
