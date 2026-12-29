(* BSIM7_15069.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15069) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=151801519192340 ops=25461374 p=12 *)
Lemma bsim_15069_00 : halts (TM_from_str "1RB0LA_1RC1LD_1LB1RF_0LE0LB_1RF0RE_0RG0RA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25461390). vm_cast_no_check (eq_refl (Some true)). Qed.
