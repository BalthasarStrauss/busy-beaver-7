(* BSIM7_15409.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15409) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42612823153528 ops=23559757 p=8 *)
Lemma bsim_15409_00 : halts (TM_from_str "1RB0RA_0RC0RA_1LD0RG_1LE0LF_1RC0LE_1LD0LA_---0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23559773). vm_cast_no_check (eq_refl (Some true)). Qed.
