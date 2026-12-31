(* BSIM7_18420.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18420) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64755651952 ops=21075990 p=12 *)
Lemma bsim_18420_00 : halts (TM_from_str "1RB0RF_0RC1RA_1LC0LD_0RE1LD_0LA1LA_1RG0RC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
