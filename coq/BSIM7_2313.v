(* BSIM7_2313.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2313) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63088174678 ops=32304485 p=12 *)
Lemma bsim_2313_00 : halts (TM_from_str "1RB0RB_1RC1RD_1LD1LF_0RG0RE_1LC1LE_0LC1RA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32304501). vm_cast_no_check (eq_refl (Some true)). Qed.
