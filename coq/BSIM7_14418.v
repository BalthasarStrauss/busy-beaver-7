(* BSIM7_14418.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14418) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21297168154832 ops=21099161 p=12 *)
Lemma bsim_14418_00 : halts (TM_from_str "1RB---_1LC0RG_0LE0LD_1LB1RB_1RE1RF_0LC1RA_0RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21099177). vm_cast_no_check (eq_refl (Some true)). Qed.
