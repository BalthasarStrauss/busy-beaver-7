(* BSIM7_6396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=428718845722 ops=118981127 p=6 *)
Lemma bsim_6396_00 : halts (TM_from_str "1RB1RD_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB0RG_0RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 118981143). vm_cast_no_check (eq_refl (Some true)). Qed.
