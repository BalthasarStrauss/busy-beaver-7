(* BSIM7_13252.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13252) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25059017742259 ops=38545440 p=12 *)
Lemma bsim_13252_00 : halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LC0LE_1LE0LB_1RE0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38545456). vm_cast_no_check (eq_refl (Some true)). Qed.
