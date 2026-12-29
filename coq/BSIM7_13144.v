(* BSIM7_13144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38944743458 ops=23654487 p=12 *)
Lemma bsim_13144_00 : halts (TM_from_str "1RB0RC_1LC1RF_1LE1LD_0RE---_0RB1LF_1LG1RA_0LD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23654503). vm_cast_no_check (eq_refl (Some true)). Qed.
