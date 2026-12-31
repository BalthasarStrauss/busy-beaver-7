(* BSIM7_16419.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16419) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95198340146523 ops=21748599 p=9 *)
Lemma bsim_16419_00 : halts (TM_from_str "1RB1LF_1LC0RE_0LD1LB_1LA0LG_1RA1RF_0LA0RB_0RA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21748615). vm_cast_no_check (eq_refl (Some true)). Qed.
