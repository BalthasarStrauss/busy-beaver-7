(* BSIM7_17136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18826700995793 ops=22258979 p=7 *)
Lemma bsim_17136_00 : halts (TM_from_str "1RB0LC_1LC0RF_1RE1LD_0LC1RA_0LD---_0RA1RG_0RD1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22258995). vm_cast_no_check (eq_refl (Some true)). Qed.
