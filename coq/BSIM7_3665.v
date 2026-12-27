(* BSIM7_3665.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3665) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19420853233262 ops=22403066 p=10 *)
Lemma bsim_3665_00 : halts (TM_from_str "1RB1RF_1RC1RG_1RD---_1LE0RA_0LB1LE_1LB1RD_0LE0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22403082). vm_cast_no_check (eq_refl (Some true)). Qed.
