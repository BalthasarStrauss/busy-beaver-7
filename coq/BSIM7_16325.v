(* BSIM7_16325.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16325) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34484771970 ops=21322637 p=12 *)
Lemma bsim_16325_00 : halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_0LE1LD_1RA1LA_1RG0RB_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21322653). vm_cast_no_check (eq_refl (Some true)). Qed.
