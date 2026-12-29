(* BSIM7_13763.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13763) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23708867055217 ops=21415870 p=10 *)
Lemma bsim_13763_00 : halts (TM_from_str "1RB0LG_0RC1RF_1LD1RE_0RE0RA_0RA1LA_1RC---_1LA0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21415886). vm_cast_no_check (eq_refl (Some true)). Qed.
