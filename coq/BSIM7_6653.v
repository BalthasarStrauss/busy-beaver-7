(* BSIM7_6653.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6653) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25010292214499 ops=20926138 p=12 *)
Lemma bsim_6653_00 : halts (TM_from_str "1RB1RC_1LA0RG_1LF1RD_1RE0RA_1LD1RB_0LA0LF_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20926154). vm_cast_no_check (eq_refl (Some true)). Qed.
