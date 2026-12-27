(* BSIM7_11216.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11216) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118013381614487 ops=46580531 p=12 *)
Lemma bsim_11216_00 : halts (TM_from_str "1RB0LG_0RC1RE_0LD0RA_1LB0RF_1RD1LF_1RG0LF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46580547). vm_cast_no_check (eq_refl (Some true)). Qed.
