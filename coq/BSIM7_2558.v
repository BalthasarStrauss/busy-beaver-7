(* BSIM7_2558.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2558) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38944743460 ops=23654297 p=12 *)
Lemma bsim_2558_00 : halts (TM_from_str "1RB1LG_0RC0RD_0LD---_0LE1RA_1RF1LA_1RD1RC_1LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23654313). vm_cast_no_check (eq_refl (Some true)). Qed.
