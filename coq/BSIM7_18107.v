(* BSIM7_18107.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18107) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25250336084414 ops=20443854 p=12 *)
Lemma bsim_18107_00 : halts (TM_from_str "1RB1RF_1LC0LB_1RD1LB_1LE1RC_0RA1RE_1LG0RF_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20443870). vm_cast_no_check (eq_refl (Some true)). Qed.
