(* BSIM7_14186.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47495599998389 ops=24322575 p=12 *)
Lemma bsim_14186_00 : halts (TM_from_str "1RB1RG_0LC---_1LD1LC_1RE0LF_0RA1RD_1RB0RD_0RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24322591). vm_cast_no_check (eq_refl (Some true)). Qed.
