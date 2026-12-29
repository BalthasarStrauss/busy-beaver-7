(* BSIM7_11872.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13739229500958 ops=31295078 p=12 *)
Lemma bsim_11872_00 : halts (TM_from_str "1RB0LA_1RC1LE_1RD1RF_0LE1RE_1LB0LB_---0RG_0RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31295094). vm_cast_no_check (eq_refl (Some true)). Qed.
