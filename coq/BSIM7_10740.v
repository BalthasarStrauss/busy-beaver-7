(* BSIM7_10740.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10740) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156363004584730 ops=45047458 p=12 *)
Lemma bsim_10740_00 : halts (TM_from_str "1RB0LF_1LC1RG_0LD0LC_1RE1LF_1RF---_1LD1RA_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45047474). vm_cast_no_check (eq_refl (Some true)). Qed.
