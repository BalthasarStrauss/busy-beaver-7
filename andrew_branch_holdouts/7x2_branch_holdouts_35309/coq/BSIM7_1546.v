(* BSIM7_1546.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1546) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=174137099507 ops=2921405 p=8 *)
Lemma bsim_1546_00 : halts (TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0LF_1LA0LG_1RB1RC_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 2921421). vm_cast_no_check (eq_refl (Some true)). Qed.
