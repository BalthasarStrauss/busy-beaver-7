(* BSIM7_10378.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10378) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44179488890676 ops=44243145 p=10 *)
Lemma bsim_10378_00 : halts (TM_from_str "1RB0RG_1RC---_1LD0RD_0RA1RE_1RA0LF_1LE1LF_1RC1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44243161). vm_cast_no_check (eq_refl (Some true)). Qed.
