(* BSIM7_11927.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11927) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56319265949 ops=35949097 p=12 *)
Lemma bsim_11927_00 : halts (TM_from_str "1RB0LB_1LC1LB_0RD1RC_1LE1RF_0LA1LA_1RG0RA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35949113). vm_cast_no_check (eq_refl (Some true)). Qed.
