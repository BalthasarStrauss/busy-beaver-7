(* BSIM7_13059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75332415995652 ops=32843502 p=12 *)
Lemma bsim_13059_00 : halts (TM_from_str "1RB0LG_0RC0RG_0LD0RA_1LE---_0LF0LC_1LG1LA_0RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32843518). vm_cast_no_check (eq_refl (Some true)). Qed.
