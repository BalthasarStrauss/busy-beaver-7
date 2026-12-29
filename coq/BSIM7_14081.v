(* BSIM7_14081.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14081) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38826901558 ops=23555490 p=12 *)
Lemma bsim_14081_00 : halts (TM_from_str "1RB1LF_1LC1LF_0RD1LB_---1RE_1RD1RF_0LB1RG_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23555506). vm_cast_no_check (eq_refl (Some true)). Qed.
