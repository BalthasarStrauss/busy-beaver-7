(* BSIM7_16922.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16922) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149700961028853 ops=22525596 p=12 *)
Lemma bsim_16922_00 : halts (TM_from_str "1RB0LB_1LC1LF_1LD1LC_0LE1LA_0RA1LE_---1RG_0LD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525612). vm_cast_no_check (eq_refl (Some true)). Qed.
