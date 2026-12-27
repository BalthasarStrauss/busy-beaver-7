(* BSIM7_10588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8478565728685 ops=26676657 p=12 *)
Lemma bsim_10588_00 : halts (TM_from_str "1RB0RD_0RC0LD_0RD1RA_1RE1RG_1LF0LF_0RD0LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26676673). vm_cast_no_check (eq_refl (Some true)). Qed.
