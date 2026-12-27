(* BSIM7_9445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177690049918316 ops=42456422 p=12 *)
Lemma bsim_9445_00 : halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1RE0RD_0RA0RF_1LA0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42456438). vm_cast_no_check (eq_refl (Some true)). Qed.
