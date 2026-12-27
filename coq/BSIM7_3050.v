(* BSIM7_3050.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3050) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21846322674 ops=35523505 p=12 *)
Lemma bsim_3050_00 : halts (TM_from_str "1RB---_0RC0LC_1LD1RB_1LE1LF_1LA1RF_1LG0RE_1LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35523521). vm_cast_no_check (eq_refl (Some true)). Qed.
