(* BSIM7_13756.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13756) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2118871739244 ops=20969801 p=12 *)
Lemma bsim_13756_00 : halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RB1LG_1RF0RB_0RG1RA_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20969817). vm_cast_no_check (eq_refl (Some true)). Qed.
