(* BSIM7_2661.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23454152576 ops=18928280 p=12 *)
Lemma bsim_2661_00 : halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE---_0LA0LB_1RG1RC_0RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 18928296). vm_cast_no_check (eq_refl (Some true)). Qed.
