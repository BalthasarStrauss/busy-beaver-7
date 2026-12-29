(* BSIM7_14004.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14004) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48829995223059 ops=23365829 p=12 *)
Lemma bsim_14004_00 : halts (TM_from_str "1RB0LG_1RC0RF_1LD0RE_1LB0LD_1RA0RA_1RC0LE_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23365845). vm_cast_no_check (eq_refl (Some true)). Qed.
