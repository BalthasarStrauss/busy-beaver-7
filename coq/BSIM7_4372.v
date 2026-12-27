(* BSIM7_4372.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4372) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80009409416296 ops=34804909 p=7 *)
Lemma bsim_4372_00 : halts (TM_from_str "1RB1RE_1LC1LE_0RG1LD_1RA0LD_---0RF_1RA1RC_1RF0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34804925). vm_cast_no_check (eq_refl (Some true)). Qed.
