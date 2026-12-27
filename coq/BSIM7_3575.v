(* BSIM7_3575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=133691921128 ops=34935405 p=12 *)
Lemma bsim_3575_00 : halts (TM_from_str "1RB0RC_1LC0LA_1LD0LB_1RE1RF_1LG0RD_1RA1LF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34935421). vm_cast_no_check (eq_refl (Some true)). Qed.
