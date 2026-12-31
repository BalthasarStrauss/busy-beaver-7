(* BSIM7_16629.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149700993860035 ops=22525596 p=12 *)
Lemma bsim_16629_00 : halts (TM_from_str "1RB0LD_0LC0RB_0LF1RD_1LE1LG_1LC1LE_0RA1LF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525612). vm_cast_no_check (eq_refl (Some true)). Qed.
