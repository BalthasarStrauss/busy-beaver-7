(* BSIM7_13509.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13509) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=178378860731 ops=23440355 p=12 *)
Lemma bsim_13509_00 : halts (TM_from_str "1RB0RB_1LC1LE_0LE0LD_1LC0LG_1RF0RA_0LB1RA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23440371). vm_cast_no_check (eq_refl (Some true)). Qed.
