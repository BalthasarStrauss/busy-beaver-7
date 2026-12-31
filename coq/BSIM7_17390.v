(* BSIM7_17390.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17390) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22379239331 ops=20938580 p=7 *)
Lemma bsim_17390_00 : halts (TM_from_str "1RB0RG_1RC0RB_1LD1RE_0LF0LC_1LD1RF_1RA0RD_---1LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20938596). vm_cast_no_check (eq_refl (Some true)). Qed.
