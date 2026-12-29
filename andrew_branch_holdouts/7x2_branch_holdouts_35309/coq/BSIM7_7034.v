(* BSIM7_7034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1037763941707 ops=246280455 p=6 *)
Lemma bsim_7034_00 : halts (TM_from_str "1RB0LA_1LC1RD_0RE1LA_1RA0RC_1LD0RF_0RC1RG_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 246280471). vm_cast_no_check (eq_refl (Some true)). Qed.
