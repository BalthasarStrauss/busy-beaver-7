(* BSIM7_4741.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4741) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100942609804201 ops=35087916 p=12 *)
Lemma bsim_4741_00 : halts (TM_from_str "1RB1RF_1LC1RB_1LD0LD_1RE0RG_1RA0LC_0RD---_0LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35087932). vm_cast_no_check (eq_refl (Some true)). Qed.
