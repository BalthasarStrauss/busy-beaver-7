(* BSIM7_17823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94212826689883 ops=23859866 p=12 *)
Lemma bsim_17823_00 : halts (TM_from_str "1RB1LG_0RC0RA_1LD1LC_1LE1RC_0LF0LC_1RG0LA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23859882). vm_cast_no_check (eq_refl (Some true)). Qed.
