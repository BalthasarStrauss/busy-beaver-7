(* BSIM7_4658.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4658) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49588051107 ops=23899300 p=12 *)
Lemma bsim_4658_00 : halts (TM_from_str "1RB0RF_0RC0RE_1LD0LA_0LE1RA_1RD1LE_1RG0RC_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23899316). vm_cast_no_check (eq_refl (Some true)). Qed.
