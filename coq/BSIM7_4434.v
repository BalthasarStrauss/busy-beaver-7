(* BSIM7_4434.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4434) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64434887750735 ops=25504815 p=12 *)
Lemma bsim_4434_00 : halts (TM_from_str "1RB0LG_1LC1RD_0LD0LC_1RE1RB_0RA0RF_0LA0RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25504831). vm_cast_no_check (eq_refl (Some true)). Qed.
