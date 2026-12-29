(* BSIM7_15322.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15322) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3570800041064 ops=23840019 p=12 *)
Lemma bsim_15322_00 : halts (TM_from_str "1RB1RD_1LC1RF_0LD1LC_0RE0LC_1LF---_0RG0RC_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23840035). vm_cast_no_check (eq_refl (Some true)). Qed.
