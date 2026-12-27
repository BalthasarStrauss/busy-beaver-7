(* BSIM7_11056.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11056) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52617260220 ops=25633862 p=12 *)
Lemma bsim_11056_00 : halts (TM_from_str "1RB0RD_1RC1RF_0LD0RG_0RE1LD_---0LF_1RA1LE_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
