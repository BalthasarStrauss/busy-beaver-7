(* BSIM7_044.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 44) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16115846836 ops=309886 p=12 *)
Lemma bsim_044_00 : halts (TM_from_str "1RB1LF_1LC0RA_0LD1LC_1LE1RD_1LA0LA_0RB1LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 309902). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16115846844 ops=309886 p=12 *)
Lemma bsim_044_01 : halts (TM_from_str "1RB1LF_1LC0RA_0LD1LC_1LE1RD_1LA0LA_0RB1LG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 309902). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16115846834 ops=309886 p=12 *)
Lemma bsim_044_02 : halts (TM_from_str "1RB1LF_1LC0RA_0LD1LC_1LE1RD_1LA0LA_0RB1LG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 309902). vm_cast_no_check (eq_refl (Some true)). Qed.
