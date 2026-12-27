(* BSIM7_4817.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86423194279 ops=28575739 p=12 *)
Lemma bsim_4817_00 : halts (TM_from_str "1RB1RD_1RC0RG_1RD1RB_1LE1LF_0LD1LA_1RG0LA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28575755). vm_cast_no_check (eq_refl (Some true)). Qed.
