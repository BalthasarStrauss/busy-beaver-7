(* BSIM7_7858.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7858) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56227706419 ops=32705023 p=8 *)
Lemma bsim_7858_00 : halts (TM_from_str "1RB0LE_1RC0LF_0LD0RG_1RF1LE_1LC1LD_0LE1RA_---1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32705039). vm_cast_no_check (eq_refl (Some true)). Qed.
