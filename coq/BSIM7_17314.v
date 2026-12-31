(* BSIM7_17314.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43271563324038 ops=20425124 p=12 *)
Lemma bsim_17314_00 : halts (TM_from_str "1RB1LB_1LC1RG_0RD0LC_1LB1LE_0LF---_1RA0RC_0RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20425140). vm_cast_no_check (eq_refl (Some true)). Qed.
