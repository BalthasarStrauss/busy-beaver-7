(* BSIM7_18876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610633002 ops=25172760 p=12 *)
Lemma bsim_18876_00 : halts (TM_from_str "1RB0RF_0LC---_1RE0LD_1LC1RB_0RG0LA_1RC1LE_1RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
