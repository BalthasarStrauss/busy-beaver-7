(* BSIM7_9796.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41830035254 ops=42935451 p=6 *)
Lemma bsim_9796_00 : halts (TM_from_str "1RB1RE_1RC1RG_1RD0LC_1LA---_1LC0RF_1LE0LG_0RA1LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42935467). vm_cast_no_check (eq_refl (Some true)). Qed.
