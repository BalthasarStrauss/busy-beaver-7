(* BSIM7_13006.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13006) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102040902110154 ops=26357634 p=12 *)
Lemma bsim_13006_00 : halts (TM_from_str "1RB1RF_1LC1RG_1RE0LD_1LB0LD_0RF0LF_0RA1RC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26357650). vm_cast_no_check (eq_refl (Some true)). Qed.
