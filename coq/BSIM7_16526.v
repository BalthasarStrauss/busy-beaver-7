(* BSIM7_16526.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16526) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14535464071963 ops=22135642 p=9 *)
Lemma bsim_16526_00 : halts (TM_from_str "1RB0RD_1RC0LC_1LD1RG_0LF0RE_---1LD_1LB0LF_0RA0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135658). vm_cast_no_check (eq_refl (Some true)). Qed.
