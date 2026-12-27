(* BSIM7_10643.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10643) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28731022487802 ops=33065193 p=12 *)
Lemma bsim_10643_00 : halts (TM_from_str "1RB0RG_1RC1RE_1LD0RA_1LE1LD_0LF0LC_1RB1RA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
