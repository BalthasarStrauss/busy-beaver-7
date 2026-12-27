(* BSIM7_10656.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10656) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30325467006420 ops=35923804 p=12 *)
Lemma bsim_10656_00 : halts (TM_from_str "1RB0RG_1RC1RA_0LD0RA_---1LE_1LF1LE_0LA1LC_1LA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35923820). vm_cast_no_check (eq_refl (Some true)). Qed.
