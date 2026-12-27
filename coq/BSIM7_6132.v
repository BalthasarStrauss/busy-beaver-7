(* BSIM7_6132.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6132) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=224873086270 ops=26290972 p=6 *)
Lemma bsim_6132_00 : halts (TM_from_str "1RB1RG_0LC0RA_1LD1LB_0LE1RA_0LF1LC_1RC---_1LC1RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26290988). vm_cast_no_check (eq_refl (Some true)). Qed.
