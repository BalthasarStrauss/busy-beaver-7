(* BSIM7_1008.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1008) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187863154033 ops=36418926 p=4 *)
Lemma bsim_1008_00 : halts (TM_from_str "1RB1RE_0RC0RA_1LD1RC_0LE0RD_0LG1RF_0RA---_1LA0RC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 36418942). vm_cast_no_check (eq_refl (Some true)). Qed.
