(* BSIM7_4998.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4998) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4683112074927 ops=23902203 p=10 *)
Lemma bsim_4998_00 : halts (TM_from_str "1RB0LA_1RC1LE_0RD0RD_1RE1RF_1LB1RA_0RG0RE_0RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23902219). vm_cast_no_check (eq_refl (Some true)). Qed.
