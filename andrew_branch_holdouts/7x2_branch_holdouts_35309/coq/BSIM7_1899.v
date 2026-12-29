(* BSIM7_1899.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1899) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2859754989035 ops=7293475 p=12 *)
Lemma bsim_1899_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC1LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7293491). vm_cast_no_check (eq_refl (Some true)). Qed.
