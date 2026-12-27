(* BSIM7_7855.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7855) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=459527367803 ops=32589022 p=8 *)
Lemma bsim_7855_00 : halts (TM_from_str "1RB1LC_0RC0RG_0LD0RB_1LE0LD_1LG1RF_---0RE_0LA0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32589038). vm_cast_no_check (eq_refl (Some true)). Qed.
