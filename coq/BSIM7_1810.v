(* BSIM7_1810.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159992946289952 ops=26433200 p=9 *)
Lemma bsim_1810_00 : halts (TM_from_str "1RB0RA_1RC1LD_1LB0RA_0RD0RE_1LF0LE_0LG---_0LC0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 26433216). vm_cast_no_check (eq_refl (Some true)). Qed.
