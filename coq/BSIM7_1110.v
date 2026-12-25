(* BSIM7_1110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29474920218 ops=21550906 p=8 *)
Lemma bsim_1110_00 : halts (TM_from_str "1RB1RF_1RC0RD_0LD---_0RE1RE_1LF1RB_0RA0LG_0LE0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21550922). vm_cast_no_check (eq_refl (Some true)). Qed.
