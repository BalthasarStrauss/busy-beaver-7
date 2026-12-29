(* BSIM7_15401.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40391548533779 ops=22944209 p=12 *)
Lemma bsim_15401_00 : halts (TM_from_str "1RB---_0LB1RC_1RD1LG_0RE1RA_1LF0RF_0LG0LF_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22944225). vm_cast_no_check (eq_refl (Some true)). Qed.
