(* BSIM7_12355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28730961568172 ops=33065193 p=12 *)
Lemma bsim_12355_00 : halts (TM_from_str "1RB1RG_1RC1RF_1LD0RG_---1LE_1LF1LE_0LA0LC_1RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
