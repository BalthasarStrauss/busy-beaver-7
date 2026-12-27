(* BSIM7_2849.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2849) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50188886765195 ops=35781529 p=12 *)
Lemma bsim_2849_00 : halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0LF1LE_1LD0LC_1LG0RA_1LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35781545). vm_cast_no_check (eq_refl (Some true)). Qed.
