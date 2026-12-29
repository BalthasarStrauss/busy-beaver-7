(* BSIM7_15279.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34836096296002 ops=26385119 p=10 *)
Lemma bsim_15279_00 : halts (TM_from_str "1RB1RF_1LC1LE_0RD0LC_1RB1RA_---1LF_1LB0RG_1RE1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26385135). vm_cast_no_check (eq_refl (Some true)). Qed.
