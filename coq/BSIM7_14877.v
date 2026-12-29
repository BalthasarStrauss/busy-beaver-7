(* BSIM7_14877.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14877) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39403679983 ops=23956809 p=12 *)
Lemma bsim_14877_00 : halts (TM_from_str "1RB1LE_1RC1RA_1LD0LB_0RE0RA_0LA1RF_1LG0RC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23956825). vm_cast_no_check (eq_refl (Some true)). Qed.
