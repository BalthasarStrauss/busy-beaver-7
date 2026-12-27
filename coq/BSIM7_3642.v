(* BSIM7_3642.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3642) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118530429976881 ops=39986430 p=12 *)
Lemma bsim_3642_00 : halts (TM_from_str "1RB0LA_1LC0RC_0RD1LA_1LB1RE_1LF1RC_0RA0RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39986446). vm_cast_no_check (eq_refl (Some true)). Qed.
