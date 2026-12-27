(* BSIM7_1833.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63615956985894 ops=26699109 p=10 *)
Lemma bsim_1833_00 : halts (TM_from_str "1RB1LC_1RC0RE_1RD0LC_1LA0RA_0RG1RF_0RC1LG_---1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26699125). vm_cast_no_check (eq_refl (Some true)). Qed.
