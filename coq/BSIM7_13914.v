(* BSIM7_13914.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27951999396 ops=23029617 p=12 *)
Lemma bsim_13914_00 : halts (TM_from_str "1RB1LC_0LC1RE_1LA0RD_1LB1RC_0RD1RF_---1RG_1LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029633). vm_cast_no_check (eq_refl (Some true)). Qed.
