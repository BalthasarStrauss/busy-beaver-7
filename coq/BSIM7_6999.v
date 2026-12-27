(* BSIM7_6999.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6999) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106676260813 ops=29766508 p=12 *)
Lemma bsim_6999_00 : halts (TM_from_str "1RB0LE_1LC1LG_0LE0RD_1RG1LB_1LF1LA_1RC1RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29766524). vm_cast_no_check (eq_refl (Some true)). Qed.
