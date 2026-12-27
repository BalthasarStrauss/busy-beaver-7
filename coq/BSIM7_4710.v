(* BSIM7_4710.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4710) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=246870888262073 ops=31743159 p=12 *)
Lemma bsim_4710_00 : halts (TM_from_str "1RB1RF_1LC0RB_0LD0LC_1RE0RG_1LF---_1RG1RA_0RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31743175). vm_cast_no_check (eq_refl (Some true)). Qed.
