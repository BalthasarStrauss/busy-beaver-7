(* BSIM7_11832.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68928547395 ops=28583901 p=8 *)
Lemma bsim_11832_00 : halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LB0LB_1RA0RE_1LD0RG_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28583917). vm_cast_no_check (eq_refl (Some true)). Qed.
