(* BSIM7_14907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54124196337 ops=26147761 p=12 *)
Lemma bsim_14907_00 : halts (TM_from_str "1RB1RA_1LC1RF_0LE1RD_1LG0RB_---0LF_1LG1LC_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147777). vm_cast_no_check (eq_refl (Some true)). Qed.
