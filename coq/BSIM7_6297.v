(* BSIM7_6297.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6297) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23152953861401 ops=25695509 p=12 *)
Lemma bsim_6297_00 : halts (TM_from_str "1RB0RC_0RC---_0RD1RG_1LE0LE_1LF1LE_1RA0LE_1RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25695525). vm_cast_no_check (eq_refl (Some true)). Qed.
