(* BSIM7_8204.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8204) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79662294083 ops=38386910 p=12 *)
Lemma bsim_8204_00 : halts (TM_from_str "1RB1RC_0LC1RA_0RA1LD_0LE0LA_0RB1LF_1LE0LG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38386926). vm_cast_no_check (eq_refl (Some true)). Qed.
