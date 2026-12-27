(* BSIM7_5988.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5988) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142209546523 ops=31395357 p=12 *)
Lemma bsim_5988_00 : halts (TM_from_str "1RB0RC_1RC1RF_0LD1LA_0LE1LD_0RA1LG_1RA0RD_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31395373). vm_cast_no_check (eq_refl (Some true)). Qed.
