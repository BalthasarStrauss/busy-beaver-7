(* BSIM7_7817.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81241837044976 ops=31525096 p=12 *)
Lemma bsim_7817_00 : halts (TM_from_str "1RB0RA_1LC0RG_1RA1LD_1RD1LE_1LF0LF_0LC1LC_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31525112). vm_cast_no_check (eq_refl (Some true)). Qed.
