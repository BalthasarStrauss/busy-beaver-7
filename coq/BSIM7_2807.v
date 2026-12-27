(* BSIM7_2807.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2807) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=189998647950420 ops=35169490 p=12 *)
Lemma bsim_2807_00 : halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_0RE1RF_1RA1RG_0RA0LD_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35169506). vm_cast_no_check (eq_refl (Some true)). Qed.
