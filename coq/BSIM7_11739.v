(* BSIM7_11739.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11739) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64434887750719 ops=25504815 p=12 *)
Lemma bsim_11739_00 : halts (TM_from_str "1RB0RA_1LC1RD_0LD0LC_1RE1RB_0RA0RF_0LA0RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25504831). vm_cast_no_check (eq_refl (Some true)). Qed.
