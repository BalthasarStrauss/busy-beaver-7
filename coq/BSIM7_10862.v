(* BSIM7_10862.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10862) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=582915012941624 ops=45639319 p=12 *)
Lemma bsim_10862_00 : halts (TM_from_str "1RB0LE_0RC1RG_1RD0RC_1LA0LB_0LF---_0LD0RB_0RB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45639335). vm_cast_no_check (eq_refl (Some true)). Qed.
