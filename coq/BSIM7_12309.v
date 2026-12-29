(* BSIM7_12309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9148401184737 ops=26629206 p=12 *)
Lemma bsim_12309_00 : halts (TM_from_str "1RB1RE_1RC1LE_0RD---_1RE0RA_1LF0LB_1RG0LE_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26629222). vm_cast_no_check (eq_refl (Some true)). Qed.
