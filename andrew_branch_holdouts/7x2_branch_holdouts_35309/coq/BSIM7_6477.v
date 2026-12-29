(* BSIM7_6477.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6477) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27009681235 ops=136563454 p=8 *)
Lemma bsim_6477_00 : halts (TM_from_str "1RB0LB_1LC0RD_0LA1LA_1LE0RD_0LF---_0RA0LG_1RA1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 136563470). vm_cast_no_check (eq_refl (Some true)). Qed.
