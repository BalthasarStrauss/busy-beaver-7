(* BSIM7_12799.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12799) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27031926276 ops=23833948 p=12 *)
Lemma bsim_12799_00 : halts (TM_from_str "1RB0RG_1LC1RA_0RD1LB_1RE1RD_0LF0LC_---1LE_0LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23833964). vm_cast_no_check (eq_refl (Some true)). Qed.
