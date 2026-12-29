(* BSIM7_3922.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3922) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94891099739 ops=35788020 p=6 *)
Lemma bsim_3922_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE1LG_1LA0LF_1RG1LB_0LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 35788036). vm_cast_no_check (eq_refl (Some true)). Qed.
