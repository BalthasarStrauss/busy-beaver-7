(* BSIM7_12723.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12723) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66962576157 ops=33776491 p=12 *)
Lemma bsim_12723_00 : halts (TM_from_str "1RB0LF_1LC1LG_1LD0LB_1RE1RD_1LF0RA_0RD1LE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33776507). vm_cast_no_check (eq_refl (Some true)). Qed.
