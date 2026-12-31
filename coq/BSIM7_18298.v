(* BSIM7_18298.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18298) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23806168750096 ops=22521820 p=12 *)
Lemma bsim_18298_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1RD_1LA---_1LF0LF_0LG0RG_1RE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22521836). vm_cast_no_check (eq_refl (Some true)). Qed.
