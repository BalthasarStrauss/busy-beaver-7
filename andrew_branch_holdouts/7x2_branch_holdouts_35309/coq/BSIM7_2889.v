(* BSIM7_2889.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36097864466 ops=26147761 p=12 *)
Lemma bsim_2889_00 : halts (TM_from_str "1RB1RA_0RC1RF_1LD1RF_0LE---_1RC0LF_1LG0RC_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147777). vm_cast_no_check (eq_refl (Some true)). Qed.
