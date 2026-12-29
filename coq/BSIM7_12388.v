(* BSIM7_12388.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12388) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49222954245580 ops=37942932 p=12 *)
Lemma bsim_12388_00 : halts (TM_from_str "1RB0LC_1RC0RF_1LA1LD_0LE1LF_1LA---_0RG0RF_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37942948). vm_cast_no_check (eq_refl (Some true)). Qed.
