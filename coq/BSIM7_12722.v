(* BSIM7_12722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47450722618457 ops=33658029 p=12 *)
Lemma bsim_12722_00 : halts (TM_from_str "1RB0RE_1LC1RF_1RD0LC_1LA0RA_0RD0LB_0RB1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33658045). vm_cast_no_check (eq_refl (Some true)). Qed.
