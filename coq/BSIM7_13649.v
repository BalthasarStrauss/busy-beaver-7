(* BSIM7_13649.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13649) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72181556108157 ops=21418883 p=7 *)
Lemma bsim_13649_00 : halts (TM_from_str "1RB0RG_1LC0RG_1RF0LD_0LE---_0LF1LE_1LC0RA_0RB0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21418899). vm_cast_no_check (eq_refl (Some true)). Qed.
