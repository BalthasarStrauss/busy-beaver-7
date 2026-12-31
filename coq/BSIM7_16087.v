(* BSIM7_16087.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16087) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17303130413959 ops=20105083 p=12 *)
Lemma bsim_16087_00 : halts (TM_from_str "1RB0LF_1LC0RF_---1LD_1LE0LE_1RB1RG_1RE0RA_0LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20105099). vm_cast_no_check (eq_refl (Some true)). Qed.
