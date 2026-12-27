(* BSIM7_11433.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11433) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173006673407301 ops=47350906 p=12 *)
Lemma bsim_11433_00 : halts (TM_from_str "1RB1LD_1RC1LF_1LA0RC_1LE0LE_1LB0RA_0LG0LA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47350922). vm_cast_no_check (eq_refl (Some true)). Qed.
