(* BSIM7_11254.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150996201218 ops=46724743 p=12 *)
Lemma bsim_11254_00 : halts (TM_from_str "1RB0RD_1LC0RF_1LD0LC_0LE1RA_1LF0RB_1LG0RD_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46724759). vm_cast_no_check (eq_refl (Some true)). Qed.
