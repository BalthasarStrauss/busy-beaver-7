(* BSIM7_5794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112328377437 ops=29121583 p=6 *)
Lemma bsim_5794_00 : halts (TM_from_str "1RB1LE_1RC---_1RD0LA_0RE0RF_1LF1RG_0LC0RA_1RE0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 29121599). vm_cast_no_check (eq_refl (Some true)). Qed.
