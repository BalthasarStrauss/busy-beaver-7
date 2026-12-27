(* BSIM7_10241.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=210499761152 ops=43883774 p=12 *)
Lemma bsim_10241_00 : halts (TM_from_str "1RB0LE_0LC1RE_---1LD_1LA0RD_0LF0LD_1RG0RA_1RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43883790). vm_cast_no_check (eq_refl (Some true)). Qed.
