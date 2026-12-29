(* BSIM7_4141.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76727029042872 ops=44780298 p=12 *)
Lemma bsim_4141_00 : halts (TM_from_str "1RB0RB_0RC1RB_1LD1RA_0LE0LD_1RF1LD_0RG---_1RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44780314). vm_cast_no_check (eq_refl (Some true)). Qed.
