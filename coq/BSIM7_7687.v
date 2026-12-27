(* BSIM7_7687.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7687) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95162687202795 ops=27943439 p=12 *)
Lemma bsim_7687_00 : halts (TM_from_str "1RB1LC_0LC1RF_1LA0RD_1LE1LD_1RF0LD_---0RG_1RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27943455). vm_cast_no_check (eq_refl (Some true)). Qed.
