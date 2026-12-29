(* BSIM7_14754.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14754) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11303310814662 ops=20821869 p=12 *)
Lemma bsim_14754_00 : halts (TM_from_str "1RB0LF_0RC---_1RD1LE_1LE0RG_1RA0LA_1LC1RC_1RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20821885). vm_cast_no_check (eq_refl (Some true)). Qed.
