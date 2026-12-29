(* BSIM7_14073.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14073) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42125243074519 ops=23523684 p=7 *)
Lemma bsim_14073_00 : halts (TM_from_str "1RB0RA_1LC1LB_0LG0RD_1RC1LE_0LF---_1RA0RF_1LD1LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23523700). vm_cast_no_check (eq_refl (Some true)). Qed.
