(* BSIM7_2420.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2420) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1306202589861 ops=33513602 p=9 *)
Lemma bsim_2420_00 : halts (TM_from_str "1RB0LE_1RC0RG_1LD1RA_0RC1LC_1RC0LF_1RA1LA_0RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 33513618). vm_cast_no_check (eq_refl (Some true)). Qed.
