(* BSIM7_13362.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7201283904740 ops=27167442 p=8 *)
Lemma bsim_13362_00 : halts (TM_from_str "1RB0LG_1RC1LG_0RD1LA_1RE---_1RF0RA_1LC0RE_0LC0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27167458). vm_cast_no_check (eq_refl (Some true)). Qed.
