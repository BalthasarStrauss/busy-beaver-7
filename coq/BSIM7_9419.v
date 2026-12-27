(* BSIM7_9419.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9419) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64583062063 ops=42318070 p=6 *)
Lemma bsim_9419_00 : halts (TM_from_str "1RB1LC_1LC1RA_0LD0LC_0RE1RB_1RD0RF_0RB0RG_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42318086). vm_cast_no_check (eq_refl (Some true)). Qed.
