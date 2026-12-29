(* BSIM7_15107.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15107) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38214771851548 ops=20627555 p=12 *)
Lemma bsim_15107_00 : halts (TM_from_str "1RB0RF_1LC1RF_0RD0LC_0LB0LE_1RE0RA_0RA1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20627571). vm_cast_no_check (eq_refl (Some true)). Qed.
