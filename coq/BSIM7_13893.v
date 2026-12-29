(* BSIM7_13893.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13893) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86512598096 ops=22478878 p=12 *)
Lemma bsim_13893_00 : halts (TM_from_str "1RB0RF_1LC1RG_---1LD_1RE1LG_0RA1LF_1RC0LD_0LD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22478894). vm_cast_no_check (eq_refl (Some true)). Qed.
