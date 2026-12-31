(* BSIM7_17503.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=427817255062 ops=24576716 p=8 *)
Lemma bsim_17503_00 : halts (TM_from_str "1RB0LA_1LC0RD_---0LD_1LE0RF_1RC1LG_1RD1RA_1LD1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24576732). vm_cast_no_check (eq_refl (Some true)). Qed.
