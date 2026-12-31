(* BSIM7_16884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68187058213773 ops=23276631 p=12 *)
Lemma bsim_16884_00 : halts (TM_from_str "1RB---_1RC0LG_1RD0RA_0LE1RE_1RA1LF_0LB0LB_1LD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23276647). vm_cast_no_check (eq_refl (Some true)). Qed.
