(* BSIM7_3760.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20320402003 ops=33612760 p=6 *)
Lemma bsim_3760_00 : halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1RD0RA_1LC0LC_0RA0RG_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 33612776). vm_cast_no_check (eq_refl (Some true)). Qed.
