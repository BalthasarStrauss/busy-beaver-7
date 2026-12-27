(* BSIM7_10682.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131972629255001 ops=41255714 p=12 *)
Lemma bsim_10682_00 : halts (TM_from_str "1RB0RF_1LC0RD_0LG0LD_1LE0LG_1LF---_1RA1RC_1RF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41255730). vm_cast_no_check (eq_refl (Some true)). Qed.
