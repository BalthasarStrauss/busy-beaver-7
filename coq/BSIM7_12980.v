(* BSIM7_12980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26029400564 ops=23775262 p=12 *)
Lemma bsim_12980_00 : halts (TM_from_str "1RB1LC_0RC0RA_0LD1RB_1LE1LC_0RF1LD_---1RG_1RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23775278). vm_cast_no_check (eq_refl (Some true)). Qed.
