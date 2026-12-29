(* BSIM7_13321.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52790626897054 ops=22735340 p=10 *)
Lemma bsim_13321_00 : halts (TM_from_str "1RB0LC_1RC0RE_1RD1LA_1LC0RF_0LE1RB_1RG1RA_---1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22735356). vm_cast_no_check (eq_refl (Some true)). Qed.
