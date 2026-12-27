(* BSIM7_10138.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=143822960002967 ops=31597351 p=12 *)
Lemma bsim_10138_00 : halts (TM_from_str "1RB0RC_1LC1LG_1RE1LD_0LB0LA_1LD1RF_1RA0RA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31597367). vm_cast_no_check (eq_refl (Some true)). Qed.
