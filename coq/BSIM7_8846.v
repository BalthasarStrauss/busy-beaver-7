(* BSIM7_8846.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8846) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=426771954886954 ops=40775093 p=12 *)
Lemma bsim_8846_00 : halts (TM_from_str "1RB0LB_1LC1RF_1RA1LD_1LE0LG_0RA0LE_0RB1RA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40775109). vm_cast_no_check (eq_refl (Some true)). Qed.
