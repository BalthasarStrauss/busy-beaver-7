(* BSIM7_15172.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15172) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54246897774 ops=26183466 p=12 *)
Lemma bsim_15172_00 : halts (TM_from_str "1RB0LF_1LC1RG_1RD1LB_---0RE_1RB1RF_1RC0LB_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26183482). vm_cast_no_check (eq_refl (Some true)). Qed.
