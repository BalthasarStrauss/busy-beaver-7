(* BSIM7_1778.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1778) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54137104023 ops=26147761 p=12 *)
Lemma bsim_1778_00 : halts (TM_from_str "1RB0RB_1LC1RE_0LD1RA_---0LE_1LF1LC_1RG1LE_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147777). vm_cast_no_check (eq_refl (Some true)). Qed.
