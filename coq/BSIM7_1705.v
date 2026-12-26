(* BSIM7_1705.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1705) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4156981246014 ops=25298178 p=12 *)
Lemma bsim_1705_00 : halts (TM_from_str "1RB1LB_1RC0RA_1LD0RB_0LE1LC_1LF1RF_1RB1LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25298194). vm_cast_no_check (eq_refl (Some true)). Qed.
