(* BSIM7_18671.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18671) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175922472816668 ops=22297512 p=10 *)
Lemma bsim_18671_00 : halts (TM_from_str "1RB0LA_1RC1RA_0LD1RE_---1LA_0RF0RG_1LF1LG_0RC0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22297528). vm_cast_no_check (eq_refl (Some true)). Qed.
