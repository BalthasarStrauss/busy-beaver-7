(* BSIM7_2592.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2592) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34841000989 ops=18011612 p=12 *)
Lemma bsim_2592_00 : halts (TM_from_str "1RB0LF_1LC1RA_1LD0RD_0RE1LB_1LF1RD_1RG1LA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 18011628). vm_cast_no_check (eq_refl (Some true)). Qed.
