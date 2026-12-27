(* BSIM7_8756.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8756) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41880840349034 ops=40496489 p=8 *)
Lemma bsim_8756_00 : halts (TM_from_str "1RB0LE_1LC1RG_1RF1LD_0LE1LD_0RB1LD_---0RA_1RC0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.
