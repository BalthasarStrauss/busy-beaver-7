(* BSIM7_11044.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11044) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94212782040864 ops=23859862 p=12 *)
Lemma bsim_11044_00 : halts (TM_from_str "1RB1RA_1RC1RA_0RD0RA_1LE0RG_0LF---_0LA0LG_1LF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23859878). vm_cast_no_check (eq_refl (Some true)). Qed.
