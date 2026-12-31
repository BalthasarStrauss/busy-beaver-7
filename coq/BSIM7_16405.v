(* BSIM7_16405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67019677409755 ops=21672105 p=12 *)
Lemma bsim_16405_00 : halts (TM_from_str "1RB---_1LC0RE_0LA1LD_1RB0LG_1RF1RF_1LD0RF_1LB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21672121). vm_cast_no_check (eq_refl (Some true)). Qed.
