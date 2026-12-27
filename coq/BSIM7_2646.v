(* BSIM7_2646.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34304090455192 ops=34669820 p=12 *)
Lemma bsim_2646_00 : halts (TM_from_str "1RB0RG_0RC0LE_1RD0LA_1LB0RA_1LF0RF_0LB0LF_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34669836). vm_cast_no_check (eq_refl (Some true)). Qed.
