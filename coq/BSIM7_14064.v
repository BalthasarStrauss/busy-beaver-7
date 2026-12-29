(* BSIM7_14064.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14064) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86512598096 ops=22478878 p=12 *)
Lemma bsim_14064_00 : halts (TM_from_str "1RB0RG_1LC1RF_0RA1RD_---1LE_1RC1LF_0LE1LG_1RD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22478894). vm_cast_no_check (eq_refl (Some true)). Qed.
