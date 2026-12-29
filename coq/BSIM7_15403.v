(* BSIM7_15403.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140859664809 ops=23040713 p=10 *)
Lemma bsim_15403_00 : halts (TM_from_str "1RB0RA_0LC0RF_1RD0LB_1RE1RG_1RA1RC_1LB1RE_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23040729). vm_cast_no_check (eq_refl (Some true)). Qed.
