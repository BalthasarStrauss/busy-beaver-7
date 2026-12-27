(* BSIM7_9444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177690049918316 ops=42456422 p=12 *)
Lemma bsim_9444_00 : halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB0LC_1RF0RE_0RD0RG_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42456438). vm_cast_no_check (eq_refl (Some true)). Qed.
