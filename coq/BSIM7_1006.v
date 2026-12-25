(* BSIM7_1006.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1006) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55949845553629 ops=36152219 p=12 *)
Lemma bsim_1006_00 : halts (TM_from_str "1RB0LG_0RC1RC_1LC0RD_1RE1LE_0RF1LA_---1RA_1RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36152235). vm_cast_no_check (eq_refl (Some true)). Qed.
