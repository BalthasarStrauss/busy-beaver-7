(* BSIM7_4330.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4330) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95213984859631 ops=28547558 p=12 *)
Lemma bsim_4330_00 : halts (TM_from_str "1RB0RG_1RC0RE_1LD---_0RA1RE_1RD1RF_1LG0RF_0LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28547574). vm_cast_no_check (eq_refl (Some true)). Qed.
