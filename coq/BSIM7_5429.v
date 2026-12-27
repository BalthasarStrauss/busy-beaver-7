(* BSIM7_5429.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=62403684072 ops=30578065 p=12 *)
Lemma bsim_5429_00 : ~ halts (TM_from_str "1RB1LD_1RC0RA_1LD1RF_0LA1LE_0LC0LB_0RB1RG_---0RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 30578081). vm_cast_no_check (eq_refl (Some false)). Qed.
