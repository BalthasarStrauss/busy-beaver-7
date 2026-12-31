(* BSIM7_18811.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18811) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25538153316784 ops=24956489 p=12 *)
Lemma bsim_18811_00 : halts (TM_from_str "1RB1LD_1LC1RD_1LA0RC_1RE0LD_1RF0RA_1RC0RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24956505). vm_cast_no_check (eq_refl (Some true)). Qed.
