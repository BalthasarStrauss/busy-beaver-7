(* BSIM7_3103.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61600422614821 ops=37209541 p=12 *)
Lemma bsim_3103_00 : halts (TM_from_str "1RB1LF_1RC---_1LD1LC_0RE0LC_1RF1RE_1RC0RG_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37209557). vm_cast_no_check (eq_refl (Some true)). Qed.
