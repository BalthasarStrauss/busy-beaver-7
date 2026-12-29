(* BSIM7_15273.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15273) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36321336010 ops=26354951 p=6 *)
Lemma bsim_15273_00 : halts (TM_from_str "1RB1LG_0LC0RB_1LE0RD_1LB0RA_1LF0LA_1RC1LD_1LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26354967). vm_cast_no_check (eq_refl (Some true)). Qed.
