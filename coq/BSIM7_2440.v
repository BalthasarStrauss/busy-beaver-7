(* BSIM7_2440.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2440) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29302203699296 ops=33699306 p=12 *)
Lemma bsim_2440_00 : halts (TM_from_str "1RB0LG_0RC0LA_1LD1RF_0LE---_0LF1LE_0RA0LA_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33699322). vm_cast_no_check (eq_refl (Some true)). Qed.
