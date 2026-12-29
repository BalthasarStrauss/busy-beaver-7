(* BSIM7_12780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32029237264281 ops=21733221 p=10 *)
Lemma bsim_12780_00 : halts (TM_from_str "1RB0LE_1RC0LA_0LD0RF_1LB0RE_1RD0LE_1RE0RG_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21733237). vm_cast_no_check (eq_refl (Some true)). Qed.
