(* BSIM7_8907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55793777473 ops=41003612 p=12 *)
Lemma bsim_8907_00 : halts (TM_from_str "1RB1RD_0LC0RC_---0LD_1RE0RF_1RA1LE_1LG1RF_1LG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41003628). vm_cast_no_check (eq_refl (Some true)). Qed.
