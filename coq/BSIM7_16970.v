(* BSIM7_16970.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16970) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50592669598 ops=23468449 p=8 *)
Lemma bsim_16970_00 : halts (TM_from_str "1RB0RA_1RC1LB_0LD1RA_1RE1RE_1LF0LE_1LA1LG_---1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23468465). vm_cast_no_check (eq_refl (Some true)). Qed.
