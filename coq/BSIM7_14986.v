(* BSIM7_14986.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14986) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54175879002 ops=26164527 p=12 *)
Lemma bsim_14986_00 : halts (TM_from_str "1RB0LG_1LB1LC_0LD1RF_1RE0LG_1RC1RD_---0RA_1LD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164543). vm_cast_no_check (eq_refl (Some true)). Qed.
