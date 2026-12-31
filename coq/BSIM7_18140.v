(* BSIM7_18140.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18140) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=980073135504 ops=21124734 p=9 *)
Lemma bsim_18140_00 : halts (TM_from_str "1RB1RG_1RC0LF_1LD1LA_1RD0LE_0LC1RF_0RB1RA_---0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21124750). vm_cast_no_check (eq_refl (Some true)). Qed.
