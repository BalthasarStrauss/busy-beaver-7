(* BSIM7_11319.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11319) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129048457677840 ops=46823271 p=9 *)
Lemma bsim_11319_00 : halts (TM_from_str "1RB1LA_1RC0LB_1RD0RG_1LE1RA_1LA0RF_0RD1RF_---0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46823287). vm_cast_no_check (eq_refl (Some true)). Qed.
