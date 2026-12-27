(* BSIM7_1795.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118748428833934 ops=26261509 p=12 *)
Lemma bsim_1795_00 : halts (TM_from_str "1RB0RA_1RC1LD_1RD0RB_1LE0RG_1RF0LE_1LC1RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26261525). vm_cast_no_check (eq_refl (Some true)). Qed.
