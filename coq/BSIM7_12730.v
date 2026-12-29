(* BSIM7_12730.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12730) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103574339508600 ops=34342108 p=7 *)
Lemma bsim_12730_00 : halts (TM_from_str "1RB---_1LC0RF_1RB1LD_0LE1RG_0RC0RA_0RD1RA_0LF0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
