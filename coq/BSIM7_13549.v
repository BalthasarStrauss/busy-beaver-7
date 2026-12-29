(* BSIM7_13549.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105868676664826 ops=27280854 p=12 *)
Lemma bsim_13549_00 : halts (TM_from_str "1RB0RF_1LC0LB_1RE1RD_0RA1RE_1LB1RD_1RA1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27280870). vm_cast_no_check (eq_refl (Some true)). Qed.
