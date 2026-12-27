(* BSIM7_9124.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90227746612 ops=27777149 p=12 *)
Lemma bsim_9124_00 : halts (TM_from_str "1RB0LE_1RC0LF_1RD0RF_1LA0LE_1RB0LB_1LA1RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27777165). vm_cast_no_check (eq_refl (Some true)). Qed.
