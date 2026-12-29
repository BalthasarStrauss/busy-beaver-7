(* BSIM7_11870.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11870) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75484312138859 ops=31101393 p=12 *)
Lemma bsim_11870_00 : halts (TM_from_str "1RB0RD_1LC1RA_0LG1LA_1RE0LD_0RF---_1RG0RF_0RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31101409). vm_cast_no_check (eq_refl (Some true)). Qed.
