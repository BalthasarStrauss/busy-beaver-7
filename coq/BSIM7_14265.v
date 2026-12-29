(* BSIM7_14265.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14265) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45371299583 ops=24286402 p=12 *)
Lemma bsim_14265_00 : halts (TM_from_str "1RB1LD_1LC1RE_1LE1RA_1LG0LB_0RB1RF_1RE0RA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24286418). vm_cast_no_check (eq_refl (Some true)). Qed.
