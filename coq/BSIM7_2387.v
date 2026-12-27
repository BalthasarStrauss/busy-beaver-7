(* BSIM7_2387.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2387) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38307941315954 ops=33065193 p=12 *)
Lemma bsim_2387_00 : halts (TM_from_str "1RB0LG_1RC1RA_1LD0LB_---1LE_1LF0RC_0LA0LG_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
