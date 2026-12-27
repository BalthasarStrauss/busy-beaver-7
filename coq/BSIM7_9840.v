(* BSIM7_9840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122928232938 ops=43095634 p=8 *)
Lemma bsim_9840_00 : halts (TM_from_str "1RB1RD_1RC0RA_1LA1LG_---0LE_1RF1LE_1LG1RG_0RE0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43095650). vm_cast_no_check (eq_refl (Some true)). Qed.
