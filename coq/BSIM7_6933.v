(* BSIM7_6933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=286276840592322 ops=20499408 p=12 *)
Lemma bsim_6933_00 : halts (TM_from_str "1RB0LE_1RC0RA_1LD1RE_1RF0LA_0LB1LF_1LA1RG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20499424). vm_cast_no_check (eq_refl (Some true)). Qed.
