(* BSIM7_16267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18125671858603 ops=21095580 p=9 *)
Lemma bsim_16267_00 : halts (TM_from_str "1RB1RG_1LC1LE_0RD1RD_1LB0RC_1LF0LD_0LA1LA_0LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21095596). vm_cast_no_check (eq_refl (Some true)). Qed.
