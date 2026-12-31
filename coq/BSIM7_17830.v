(* BSIM7_17830.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18043043963647 ops=24613700 p=8 *)
Lemma bsim_17830_00 : halts (TM_from_str "1RB1LE_1RC0LA_1RD0RF_1LB0LE_0LD0RA_1RB1RG_0LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24613716). vm_cast_no_check (eq_refl (Some true)). Qed.
